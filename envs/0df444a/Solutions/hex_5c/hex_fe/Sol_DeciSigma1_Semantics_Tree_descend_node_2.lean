-- Prove2me | solution 2 for DeciSigma1.Semantics.Tree.descend_node
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:28.927266+00:00
-- url     : https://prove2.me/submissions/edf62cf2-f752-4176-8823-bca7acfcd869

module
public import Definitions.hex_f3.hex_7a.Def_LeanPool_DeciSigma1_Semantics_Tree
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_d5.hex_16.Def_LeanPool_DeciSigma1_Semantics_Order
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics
variable {n : ℕ}
open DeciSigma1.Semantics.Tree
theorem solution (a : Fin n → Tree n) (i : Fin n) :
    descend (Tree.node a) i = a i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
