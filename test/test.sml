(* Tests for sml-lambda: untyped lambda calculus + STLC.

   Reference vectors:
     - (\x. x) y           normalizes to  y
     - succ (church 1)     normalizes to  church 2   (alpha-equal)
     - S K K               behaves as     I
     - \x:a. x             typechecks to   a -> a
     - \x. x x             fails STLC typecheck (NONE). *)

structure Tests =
struct
  open Harness
  structure La = Lambda
  structure ST = Lambda.Stlc

  fun nf t = valOf (La.normalize 1000 t)

  (* combinators *)
  val i = La.parse "\\x. x"
  val k = La.parse "\\x y. x"
  val s = La.parse "\\x y z. x z (y z)"
  val succ = La.parse "\\n f x. f (n f x)"

  fun tyOptEq (SOME a) (SOME b) = ST.tyEq a b
    | tyOptEq NONE NONE = true
    | tyOptEq _ _ = false

  fun runAll () =
    let
      open La
      val () = section "parse: structure"
      val () = check "\\x. x"        (parse "\\x. x" = Lam ("x", Var "x"))
      val () = check "fn x => x"     (parse "fn x => x" = Lam ("x", Var "x"))
      val () = check "\\x y. x = \\x. \\y. x"
                 (parse "\\x y. x" = Lam ("x", Lam ("y", Var "x")))
      val () = check "application left assoc"
                 (parse "x y z" = App (App (Var "x", Var "y"), Var "z"))
      val () = check "body extends right"
                 (parse "\\x. x y" = Lam ("x", App (Var "x", Var "y")))
      val () = check "parenthesised lambda arg"
                 (parse "f (\\x. x)" = App (Var "f", Lam ("x", Var "x")))
      val () = check "nested parens"
                 (parse "(x y) z" = App (App (Var "x", Var "y"), Var "z"))

      val () = section "parse: errors"
      val () = checkRaises "no dot"        (fn () => parse "\\x x")
      val () = checkRaises "no binder"     (fn () => parse "\\. x")
      val () = checkRaises "unbalanced ("  (fn () => parse "(x")
      val () = checkRaises "trailing )"    (fn () => parse "x )")

      val () = section "pretty + round trip"
      val () = checkString "pretty \\x. x"  ("\\x. x", pretty i)
      val () = checkString "pretty x y z"   ("x y z", pretty (parse "x y z"))
      val () = checkString "pretty \\x y. x" ("\\x y. x", pretty k)
      val () = checkString "pretty redex"
                 ("(\\x. x) y", pretty (App (Lam ("x", Var "x"), Var "y")))
      val () = checkString "pretty right-nested app"
                 ("x (y z)", pretty (App (Var "x", App (Var "y", Var "z"))))
      val rt = ["\\x. x y", "\\x y z. x z (y z)", "f (\\x. x) g", "(\\x. x x) y"]
      val () = check "parse o pretty is alpha-equal"
                 (List.all (fn str => alphaEq (parse (pretty (parse str))) (parse str)) rt)

      val () = section "isName / wellFormed"
      val () = List.app (fn n => check ("isName " ^ n) (isName n))
                 ["x", "_", "x'", "fn'", "fnx", "Fn", "a_1'"]
      val () = List.app (fn n => check ("not isName \"" ^ n ^ "\"") (not (isName n)))
                 ["", "fn", "a b", " a", "1a", "'a", "a.b", "a(", "=>"]
      fun back t = SOME (parse (pretty t)) handle Parse _ => NONE
      fun survives t = back t = SOME t
      val odd = [ App (Var "a b", Var "c"), Var "fn", Lam ("fn", Var "x")
                , Lam ("", Var "x"), Lam ("x", Var "x.y"), Var "" ]
      val () = check "ill-formed terms are recognised"
                 (List.all (fn t => not (wellFormed t)) odd)
      val () = check "and are those that do not survive parse o pretty"
                 (List.all (fn t => not (survives t)) odd)
      val fine = [ App (Var "fn'", App (Lam ("x", Var "x"), Lam ("y'", Var "_")))
                 , App (App (Lam ("x", App (Var "x", Var "x")), Var "a"), Lam ("z", Var "a"))
                 , Lam ("a", App (Lam ("b", Var "b"), App (Var "a", Var "a"))) ]
      val () = check "well-formed terms are recognised" (List.all wellFormed fine)
      val () = check "and survive parse o pretty exactly" (List.all survives fine)

      val () = section "freeVars / isClosed"
      val () = checkStringList "fv(\\x. x y) = [y]" (["y"], freeVars (parse "\\x. x y"))
      val () = checkStringList "fv(x y) = [x,y]"    (["x", "y"], freeVars (parse "x y"))
      val () = checkStringList "fv(\\x. x) = []"    ([], freeVars i)
      val () = checkBool "isClosed I"     (true,  isClosed i)
      val () = checkBool "isClosed S"     (true,  isClosed s)
      val () = checkBool "x not closed"   (false, isClosed (parse "x"))

      val () = section "subst (capture-avoiding)"
      val () = check "subst x:=z in (x y)"
                 (subst "x" (Var "z") (parse "x y") = parse "z y")
      val () = check "subst into shadowed binder is identity"
                 (alphaEq (subst "x" (Var "z") (parse "\\x. x")) i)
      (* subst x:=y into (\\y. x) must rename to avoid capture: result = \\w. y *)
      val captured = subst "x" (Var "y") (parse "\\y. x")
      val () = check "capture avoided" (alphaEq captured (parse "\\w. y"))
      val () = checkBool "capture really avoided (not \\y.y)"
                 (false, alphaEq captured i)

      val () = section "alphaEq"
      val () = checkBool "\\x.x == \\y.y"      (true,  alphaEq (parse "\\x. x") (parse "\\y. y"))
      val () = checkBool "\\x.x /= \\y.z"      (false, alphaEq (parse "\\x. x") (parse "\\y. z"))
      val () = checkBool "\\x y.x == \\a b.a"  (true,  alphaEq (parse "\\x y. x") (parse "\\a b. a"))
      val () = checkBool "\\x y.x /= \\x y.y"  (false, alphaEq (parse "\\x y. x") (parse "\\x y. y"))
      val () = checkBool "free x == free x"    (true,  alphaEq (parse "x") (parse "x"))
      val () = checkBool "free x /= free y"    (false, alphaEq (parse "x") (parse "y"))

      val () = section "betaStep / normalize"
      val () = check "betaStep (\\x.x) y = y"
                 (betaStep (parse "(\\x. x) y") = SOME (Var "y"))
      val () = checkBool "betaStep on NF = NONE"
                 (true, betaStep (Var "x") = NONE)
      val () = check "(\\x. x) y normalizes to y"
                 (alphaEq (nf (parse "(\\x. x) y")) (Var "y"))
      val () = check "K a b normalizes to a"
                 (alphaEq (nf (parse "(\\x y. x) a b")) (Var "a"))
      val () = check "normalize of NF is itself"
                 (alphaEq (nf (parse "\\x. x")) i)
      val omega = parse "(\\x. x x) (\\x. x x)"
      val () = checkBool "omega exceeds cap -> NONE" (true, normalize 50 omega = NONE)

      val () = section "Church numerals"
      val () = check "church 0 = \\f x. x"
                 (alphaEq (church 0) (parse "\\f x. x"))
      val () = check "church 2 = \\f x. f (f x)"
                 (alphaEq (church 2) (parse "\\f x. f (f x)"))
      val () = check "succ (church 1) = church 2"
                 (alphaEq (nf (App (succ, church 1))) (church 2))
      val () = check "succ (church 0) = church 1"
                 (alphaEq (nf (App (succ, church 0))) (church 1))
      val () = check "succ (succ (church 0)) = church 2"
                 (alphaEq (nf (App (succ, App (succ, church 0)))) (church 2))

      val () = check "church 3 is built exactly"
                 (church 3 = parse "\\f x. f (f (f x))")
      fun raisesDomain n = (ignore (church n); false) handle Domain => true | _ => false
      val () = check "church ~1 raises Domain" (raisesDomain ~1)
      val () = check "church ~1000 raises Domain" (raisesDomain ~1000)

      val () = section "combinators: S K K = I"
      val () = check "S K K x = x"
                 (alphaEq (nf (App (App (App (s, k), k), Var "a"))) (Var "a"))
      val () = check "S K K = I"
                 (alphaEq (nf (App (App (s, k), k))) i)
      val () = check "K x y = x"
                 (alphaEq (nf (App (App (k, Var "p"), Var "q"))) (Var "p"))

      val () = section "STLC typecheck"
      val idA = ST.Lam ("x", ST.Base "a", ST.V "x")
      val () = check "\\x:a. x  :  a -> a"
                 (tyOptEq (ST.typecheck [] idA)
                          (SOME (ST.Arrow (ST.Base "a", ST.Base "a"))))
      val selfApp = ST.Lam ("x", ST.Base "a", ST.App (ST.V "x", ST.V "x"))
      val () = checkBool "\\x. x x is ill-typed (NONE)"
                 (true, ST.typecheck [] selfApp = NONE)
      (* apply combinator: \\f:a->b. \\x:a. f x  :  (a->b) -> a -> b *)
      val appK = ST.Lam ("f", ST.Arrow (ST.Base "a", ST.Base "b"),
                   ST.Lam ("x", ST.Base "a", ST.App (ST.V "f", ST.V "x")))
      val () = check "apply combinator type"
                 (tyOptEq (ST.typecheck [] appK)
                    (SOME (ST.Arrow (ST.Arrow (ST.Base "a", ST.Base "b"),
                                     ST.Arrow (ST.Base "a", ST.Base "b")))))
      val () = checkBool "type mismatch in application -> NONE"
                 (true, ST.typecheck [("y", ST.Base "b")]
                          (ST.App (idA, ST.V "y")) = NONE)
      val () = check "well-typed application -> SOME a"
                 (tyOptEq (ST.typecheck [("y", ST.Base "a")] (ST.App (idA, ST.V "y")))
                          (SOME (ST.Base "a")))
      val () = check "context variable lookup"
                 (tyOptEq (ST.typecheck [("y", ST.Base "a")] (ST.V "y"))
                          (SOME (ST.Base "a")))
      val () = checkBool "unbound variable -> NONE"
                 (true, ST.typecheck [] (ST.V "y") = NONE)

      val () = section "STLC types"
      val () = checkBool "tyEq reflexive"
                 (true, ST.tyEq (ST.Arrow (ST.Base "a", ST.Base "b"))
                                (ST.Arrow (ST.Base "a", ST.Base "b")))
      val () = checkBool "tyEq distinguishes"
                 (false, ST.tyEq (ST.Base "a") (ST.Base "b"))
      val () = checkString "tyToString right-assoc"
                 ("a -> b -> c",
                  ST.tyToString (ST.Arrow (ST.Base "a",
                                   ST.Arrow (ST.Base "b", ST.Base "c"))))
      val () = checkString "tyToString left needs parens"
                 ("(a -> b) -> c",
                  ST.tyToString (ST.Arrow (ST.Arrow (ST.Base "a", ST.Base "b"),
                                           ST.Base "c")))
    in
      Harness.run ()
    end

  val run = runAll
end
