(* lambda.sml - untyped lambda calculus + simply-typed lambda calculus.

   Substitution is capture-avoiding: when substituting into `Lam (y, b)` and
   the replacement mentions `y` free, the binder is renamed to a fresh primed
   name first.  Reduction is normal-order: `betaStep` finds the leftmost-
   outermost redex (reducing under lambdas once the spine is normal), and
   `normalize` iterates it under a step cap so divergent terms terminate with
   NONE.  The parser is a hand-rolled recursive-descent parser. *)

structure Lambda :> LAMBDA =
struct
  datatype term = Var of string | Lam of string * term | App of term * term

  exception Parse of string

  (* ---------------------------------------------------------------- *)
  (* free variables (sorted, unique)                                   *)

  fun insert (x, []) = [x]
    | insert (x, y :: ys) =
        (case String.compare (x, y) of
           LESS => x :: y :: ys
         | EQUAL => y :: ys
         | GREATER => y :: insert (x, ys))

  fun mem x xs = List.exists (fn y => y = x) xs

  fun freeVars t =
    let
      fun go (Var x, bound, acc) = if mem x bound then acc else insert (x, acc)
        | go (Lam (x, b), bound, acc) = go (b, x :: bound, acc)
        | go (App (f, a), bound, acc) = go (a, bound, go (f, bound, acc))
    in go (t, [], []) end

  fun isClosed t = List.null (freeVars t)

  (* ---------------------------------------------------------------- *)
  (* capture-avoiding substitution                                     *)

  fun fresh base avoid =
    let fun try cand = if mem cand avoid then try (cand ^ "'") else cand
    in try (base ^ "'") end

  fun subst x s t =
    case t of
      Var y => if y = x then s else t
    | App (f, a) => App (subst x s f, subst x s a)
    | Lam (y, b) =>
        if y = x then t                          (* x is shadowed here *)
        else if not (mem y (freeVars s)) then Lam (y, subst x s b)
        else
          let
            val y' = fresh y (x :: freeVars s @ freeVars b)
            val b' = subst y (Var y') b
          in Lam (y', subst x s b') end

  (* ---------------------------------------------------------------- *)
  (* alpha-equivalence                                                 *)

  fun alphaEq t1 t2 =
    let
      fun look x [] = NONE
        | look x ((k, d) :: rest) = if k = x then SOME d else look x rest
      fun go (Var x, Var y, e1, e2, _) =
            (case (look x e1, look y e2) of
               (SOME i, SOME j) => i = j
             | (NONE, NONE) => x = y
             | _ => false)
        | go (Lam (x, b1), Lam (y, b2), e1, e2, d) =
            go (b1, b2, (x, d) :: e1, (y, d) :: e2, d + 1)
        | go (App (f1, a1), App (f2, a2), e1, e2, d) =
            go (f1, f2, e1, e2, d) andalso go (a1, a2, e1, e2, d)
        | go _ = false
    in go (t1, t2, [], [], 0) end

  (* ---------------------------------------------------------------- *)
  (* normal-order reduction                                            *)

  fun betaStep t =
    case t of
      App (Lam (x, b), arg) => SOME (subst x arg b)
    | App (f, a) =>
        (case betaStep f of
           SOME f' => SOME (App (f', a))
         | NONE => (case betaStep a of
                      SOME a' => SOME (App (f, a'))
                    | NONE => NONE))
    | Lam (x, b) => (case betaStep b of SOME b' => SOME (Lam (x, b')) | NONE => NONE)
    | Var _ => NONE

  fun normalize cap t =
    let
      fun go (n, t) =
        if n > cap then NONE
        else case betaStep t of NONE => SOME t | SOME t' => go (n + 1, t')
    in go (0, t) end

  fun church n =
    let
      fun body (0, acc) = acc
        | body (k, acc) = body (k - 1, App (Var "f", acc))
    in
      if n < 0 then raise Domain
      else Lam ("f", Lam ("x", body (n, Var "x")))
    end

  (* ---------------------------------------------------------------- *)
  (* tokenizer + recursive-descent parser                              *)

  datatype tok = TVar of string | TLam | TDot | TLP | TRP

  fun isIdStart c = Char.isAlpha c orelse c = #"_"
  fun isIdChar  c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"

  (* the names that lex back to a single TVar: identifiers except `fn` *)
  fun isName s =
    s <> "" andalso s <> "fn" andalso isIdStart (String.sub (s, 0))
    andalso CharVector.all isIdChar s

  fun wellFormed (Var x) = isName x
    | wellFormed (Lam (x, b)) = isName x andalso wellFormed b
    | wellFormed (App (f, a)) = wellFormed f andalso wellFormed a

  fun tokenize s =
    let
      fun takeId chars =
        let
          fun go (acc, c :: cs) =
                if isIdChar c then go (c :: acc, cs)
                else (String.implode (List.rev acc), c :: cs)
            | go (acc, []) = (String.implode (List.rev acc), [])
        in go ([], chars) end
      fun lex [] = []
        | lex (c :: rest) =
            if Char.isSpace c then lex rest
            else
              case c of
                #"\\" => TLam :: lex rest
              | #"." => TDot :: lex rest
              | #"(" => TLP :: lex rest
              | #")" => TRP :: lex rest
              | #"=" => (case rest of #">" :: r => TDot :: lex r
                                    | _ => raise Parse "expected '>' after '='")
              | _ =>
                  if isIdStart c then
                    let val (name, r) = takeId (c :: rest)
                    in (if name = "fn" then TLam else TVar name) :: lex r end
                  else raise Parse ("unexpected character: " ^ String.str c)
    in lex (String.explode s) end

  fun parse s =
    let
      val toks = tokenize s

      fun pTerm (ts as (TLam :: _)) = pLam ts
        | pTerm ts = pApp ts
      and pLam (TLam :: ts) =
            let
              fun binders (TVar v :: r) =
                    let val (vs, r') = binders r in (v :: vs, r') end
                | binders r = ([], r)
              val (vs, r) =
                case ts of
                  TVar _ :: _ => binders ts
                | _ => raise Parse "expected a binder after lambda"
              val r2 = case r of TDot :: r' => r' | _ => raise Parse "expected '.' or '=>'"
              val (body, r3) = pTerm r2
            in (List.foldr (fn (v, acc) => Lam (v, acc)) body vs, r3) end
        | pLam _ = raise Parse "expected lambda"
      and pApp ts =
            let
              val (a, ts') = pAtom ts
              fun loop (acc, ts) =
                case ts of
                  TVar _ :: _ => let val (b, ts') = pAtom ts in loop (App (acc, b), ts') end
                | TLP :: _ => let val (b, ts') = pAtom ts in loop (App (acc, b), ts') end
                | _ => (acc, ts)
            in loop (a, ts') end
      and pAtom (TVar v :: ts) = (Var v, ts)
        | pAtom (TLP :: ts) =
            let val (t, ts') = pTerm ts
            in case ts' of TRP :: r => (t, r) | _ => raise Parse "expected ')'" end
        | pAtom [] = raise Parse "unexpected end of input"
        | pAtom _ = raise Parse "expected an atom (variable or '(')"

      val (t, rest) = pTerm toks
    in case rest of [] => t | _ => raise Parse "trailing tokens" end

  (* ---------------------------------------------------------------- *)
  (* pretty-printer                                                    *)

  fun pretty t =
    let
      fun gather (Lam (x, b)) = let val (vs, body) = gather b in (x :: vs, body) end
        | gather t = ([], t)
      fun go (Var x) = x
        | go (t as Lam _) =
            let val (vs, body) = gather t
            in "\\" ^ String.concatWith " " vs ^ ". " ^ go body end
        | go (App (f, a)) = goFun f ^ " " ^ goArg a
      and goFun (t as Var _) = go t
        | goFun (t as App _) = go t
        | goFun t = "(" ^ go t ^ ")"          (* a lambda as function head *)
      and goArg (t as Var _) = go t
        | goArg t = "(" ^ go t ^ ")"          (* app/lambda argument *)
    in go t end

  (* ---------------------------------------------------------------- *)
  (* simply-typed lambda calculus                                      *)

  structure Stlc =
  struct
    datatype ty = TVar | Base of string | Arrow of ty * ty
    datatype tm = V of string | Lam of string * ty * tm | App of tm * tm

    type context = (string * ty) list

    fun tyEq TVar TVar = true
      | tyEq (Base a) (Base b) = a = b
      | tyEq (Arrow (a, b)) (Arrow (c, d)) = tyEq a c andalso tyEq b d
      | tyEq _ _ = false

    fun tyToString TVar = "*"
      | tyToString (Base s) = s
      | tyToString (Arrow (a, b)) =
          let
            val ls = case a of Arrow _ => "(" ^ tyToString a ^ ")" | _ => tyToString a
          in ls ^ " -> " ^ tyToString b end

    fun lookup x [] = NONE
      | lookup x ((k, v) :: rest) = if k = x then SOME v else lookup x rest

    fun typecheck ctx (V x) = lookup x ctx
      | typecheck ctx (Lam (x, ty, body)) =
          (case typecheck ((x, ty) :: ctx) body of
             SOME tb => SOME (Arrow (ty, tb))
           | NONE => NONE)
      | typecheck ctx (App (f, a)) =
          (case (typecheck ctx f, typecheck ctx a) of
             (SOME (Arrow (t1, t2)), SOME ta) =>
               if tyEq t1 ta then SOME t2 else NONE
           | _ => NONE)
  end
end
