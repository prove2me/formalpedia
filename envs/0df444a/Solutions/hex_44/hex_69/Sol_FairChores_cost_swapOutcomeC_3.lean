-- Prove2me | solution 3 for FairChores.cost_swapOutcomeC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:31.367141+00:00
-- url     : https://prove2.me/submissions/02cd2699-aaec-4895-9adf-bb94adf239bf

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
  | (try unfold cost; try unfold swapOutcomeC; try unfold Equiv.swap; first | rfl | omega | ring | norm_num | simp_all | grind)
