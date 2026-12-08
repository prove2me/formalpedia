-- Prove2me | solution 3 for FairSelling.util_swapOutcome
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:11.903522+00:00
-- url     : https://prove2.me/submissions/8a60ffef-03e1-421a-a9e3-fe506626dfba

import Mathlib
import Definitions.hex_4b.hex_3a.Def_RequestProject_SmallN
import Definitions.hex_63.hex_1c.Def_RequestProject_TwoAgents
set_option autoImplicit true
open scoped BigOperators
open FairSelling
variable {G : Type*} [Fintype G] [DecidableEq G]
omit [Fintype G] [DecidableEq G]
theorem solution (w : G → ℝ) (o : Outcome G 2) (j : Fin 2) :
    util w (swapOutcome o) j = util w o (Equiv.swap 0 1 j) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold util; try unfold swapOutcome; try unfold Equiv.swap; first | rfl | omega | ring | norm_num | simp_all | grind)
