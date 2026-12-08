-- Prove2me | solution 2 for CongruenceSubgroup.one_mem_strictPeriods_Gamma0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:01.780286+00:00
-- url     : https://prove2.me/submissions/de2863d9-fb98-4271-86bb-3f3bc3878a87

import Mathlib

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
theorem solution (N : ℕ) : (1 : ℝ) ∈ (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma0 N)).strictPeriods := by
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp)
  | (dsimp; try rfl; try simp)
  | ring
  | omega
  | grind
  | aesop
