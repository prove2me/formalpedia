-- Prove2me | solution 2 for FairChores.maxCost_assignOutcome
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:51:47.53809+00:00
-- url     : https://prove2.me/submissions/7b4b0105-4ba2-4892-83eb-b89558ba31b6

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
