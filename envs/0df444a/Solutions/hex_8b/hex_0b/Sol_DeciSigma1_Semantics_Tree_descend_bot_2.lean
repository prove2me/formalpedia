-- Prove2me | solution 2 for DeciSigma1.Semantics.Tree.descend_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:56.766041+00:00
-- url     : https://prove2.me/submissions/6a8a8359-6760-4379-baae-fe5b38714fcd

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
theorem solution (i : Fin n) : descend Tree.bot i = Tree.bot := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
