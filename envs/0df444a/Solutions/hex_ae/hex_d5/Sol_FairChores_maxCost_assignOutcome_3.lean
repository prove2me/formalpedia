-- Prove2me | solution 3 for FairChores.maxCost_assignOutcome
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:49.318619+00:00
-- url     : https://prove2.me/submissions/6801a8b2-b16f-41ed-bfe3-0dd58a42e0de

import Mathlib
import Definitions.hex_3c.hex_f4.Def_RequestProject_ChoresModel
import Definitions.hex_67.hex_0b.Def_RequestProject_ChoresMMSPartition
set_option autoImplicit true
open scoped BigOperators
open FairChores
variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ}
omit [DecidableEq T]
theorem solution (c : T → ℝ) (assign : T → Option (Fin n)) (m : Fin n → ℝ) :
    maxCost c (assignOutcome assign m) = maxCostData c assign m := by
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
  | (try unfold maxCost; try unfold assignOutcome; try unfold assign; first | rfl | omega | ring | norm_num | simp_all | grind)
