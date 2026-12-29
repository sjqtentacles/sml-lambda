(* lambda.sig

   The untyped lambda calculus plus the simply-typed lambda calculus (STLC),
   in pure Standard ML.

   Untyped terms:

       datatype term = Var of string | Lam of string * term | App of term * term

   A hand-rolled recursive-descent parser (no vendored dependency) accepts both
   `\x. x y` and `fn x => x y`; consecutive binders may be grouped (`\x y. t`
   abbreviates `\x. \y. t`); application is left-associative; and a lambda's
   body extends as far right as possible.  A lambda in *argument* position must
   be parenthesised, e.g. `f (\x. x)`.

   Reduction is normal-order (leftmost-outermost), reducing under lambdas to
   reach a (beta) normal form; `normalize` takes a step cap and returns NONE if
   the cap is exceeded, so divergent terms never loop forever.

   STLC lives in the `Stlc` substructure with its own type-annotated terms and
   a `typecheck`.

   No FFI, threads, clock or randomness: deterministic and identical under
   MLton and Poly/ML.  Fresh-variable generation (for capture-avoiding
   substitution) is a deterministic primed-name scheme. *)

signature LAMBDA =
sig
  datatype term = Var of string | Lam of string * term | App of term * term

  exception Parse of string

  val parse     : string -> term

  (* `pretty` prints names verbatim, so parse (pretty t) = t holds exactly when
     `wellFormed t`. A term built by hand with any other name (`Var "a b"`,
     `Var "fn"`) may print to text that `parse` rejects or reads differently. *)
  val pretty    : term -> string

  (* a name that `parse` can produce: a letter or `_`, then letters, digits,
     `_` or `'`; but not the keyword `fn` *)
  val isName     : string -> bool
  val wellFormed : term -> bool                       (* every name isName *)

  val freeVars  : term -> string list                 (* sorted, unique *)
  val isClosed  : term -> bool

  (* capture-avoiding substitution: subst x s t = t[x := s] *)
  val subst     : string -> term -> term -> term

  (* alpha-equivalence (equality up to consistent renaming of bound vars) *)
  val alphaEq   : term -> term -> bool

  (* one normal-order beta step, or NONE if already in normal form *)
  val betaStep  : term -> term option

  (* normal-order reduction to normal form, bounded by a step cap;
     NONE if the cap is reached before a normal form is found *)
  val normalize : int -> term -> term option

  (* Church numeral  n  =  \f x. f (f ... (f x))  with n applications;
     raises Domain if n < 0 *)
  val church    : int -> term

  structure Stlc :
  sig
    datatype ty = TVar | Base of string | Arrow of ty * ty
    datatype tm = V of string | Lam of string * ty * tm | App of tm * tm

    type context = (string * ty) list

    val tyEq       : ty -> ty -> bool
    val tyToString : ty -> string

    (* infer the type of a term in a context, or NONE if ill-typed *)
    val typecheck  : context -> tm -> ty option
  end
end
