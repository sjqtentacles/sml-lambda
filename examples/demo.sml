(* demo.sml - normalize a few lambda terms, build Church numerals, and run the
   STLC typechecker.  Deterministic: identical output on every run and both
   compilers. *)

structure La = Lambda
structure ST = Lambda.Stlc

fun nf t = case La.normalize 1000 t of SOME r => r | NONE => La.Var "<diverged>"

fun show (label, t) = print ("  " ^ label ^ "  ~~>  " ^ La.pretty (nf t) ^ "\n")

val () = print "Normal-order reduction (untyped):\n"
val () = show ("(\\x. x) y", La.parse "(\\x. x) y")
val () = show ("(\\x y. x) a b", La.parse "(\\x y. x) a b")
val () = show ("S K K a", La.parse "(\\x y z. x z (y z)) (\\x y. x) (\\x y. x) a")

val () = print "\nChurch numerals  (succ = \\n f x. f (n f x)):\n"
val succ = La.parse "\\n f x. f (n f x)"
val two = nf (La.App (succ, La.church 1))
val () = print ("  succ (church 1) = " ^ La.pretty two ^ "\n")
val () = print ("  alpha-equal to church 2? "
                ^ Bool.toString (La.alphaEq two (La.church 2)) ^ "\n")

val () = print "\nSimply-typed lambda calculus:\n"
val idA = ST.Lam ("x", ST.Base "a", ST.V "x")
val () = print ("  \\x:a. x       :  "
                ^ (case ST.typecheck [] idA of
                     SOME ty => ST.tyToString ty
                   | NONE => "ill-typed") ^ "\n")
val selfApp = ST.Lam ("x", ST.Base "a", ST.App (ST.V "x", ST.V "x"))
val () = print ("  \\x:a. x x     :  "
                ^ (case ST.typecheck [] selfApp of
                     SOME ty => ST.tyToString ty
                   | NONE => "ill-typed (no finite type)") ^ "\n")
val appK = ST.Lam ("f", ST.Arrow (ST.Base "a", ST.Base "b"),
             ST.Lam ("x", ST.Base "a", ST.App (ST.V "f", ST.V "x")))
val () = print ("  \\f:a->b. \\x:a. f x :  "
                ^ (case ST.typecheck [] appK of
                     SOME ty => ST.tyToString ty
                   | NONE => "ill-typed") ^ "\n")
