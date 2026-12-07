-- Prove2me | solution 2 for FairChores.cost_swapOutcomeC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:00.710599+00:00
-- url     : https://prove2.me/submissions/cdc24311-8945-45c1-b3e2-cbde779660c5

import Mathlib
import Definitions.hex_67.hex_0b.Def_RequestProject_ChoresMMSPartition
import Definitions.hex_89.hex_ac.Def_RequestProject_ChoresPreAlloc
import Definitions.hex_29.hex_59.Def_RequestProject_ChoresTwoAgents
set_option autoImplicit true
open scoped BigOperators
open FairChores
variable {T : Type*} [Fintype T] [DecidableEq T]
omit [Fintype T] [DecidableEq T]
theorem solution (c : T → ℝ) (o : Outcome T 2) (j : Fin 2) :
    cost c (swapOutcomeC o) j = cost c o (Equiv.swap 0 1 j) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
