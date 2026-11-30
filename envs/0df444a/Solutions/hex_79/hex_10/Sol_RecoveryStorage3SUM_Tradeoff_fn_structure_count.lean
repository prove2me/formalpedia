-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.fn_structure_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:37:24.403462+00:00
-- url     : https://prove2.me/submissions/7236c82f-039d-4f28-92f7-77d0c107a755

import Mathlib
set_option autoImplicit false
theorem solution (n δ J K cJ cK : ℝ) (hn : 1 < n) (hJ0 : 0 ≤ J) (hK0 : 0 ≤ K)
    (hJ : J ≤ cJ * Real.log n) (hK : K ≤ cK * Real.log n) :
    J * K * (6 * n ^ δ * Real.log n ^ 2) ≤ 6 * cJ * cK * n ^ δ * Real.log n ^ 4 := by
  have hlog : 0 < Real.log n := Real.log_pos hn
  have hL : 0 ≤ 6 * n ^ δ * Real.log n ^ 2 := by positivity
  have hcJ : 0 ≤ cJ * Real.log n := hJ0.trans hJ
  have hJK : J * K ≤ (cJ * Real.log n) * (cK * Real.log n) := mul_le_mul hJ hK hK0 hcJ
  calc J * K * (6 * n ^ δ * Real.log n ^ 2)
      ≤ (cJ * Real.log n) * (cK * Real.log n) * (6 * n ^ δ * Real.log n ^ 2) :=
        mul_le_mul_of_nonneg_right hJK hL
    _ = 6 * cJ * cK * n ^ δ * Real.log n ^ 4 := by ring
