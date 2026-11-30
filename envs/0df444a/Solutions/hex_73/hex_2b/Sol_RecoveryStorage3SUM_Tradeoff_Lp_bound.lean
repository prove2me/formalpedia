-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.Lp_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:06:10.993793+00:00
-- url     : https://prove2.me/submissions/214e8f2a-116c-435d-8653-9c5d8ede5945

import Mathlib

set_option autoImplicit false

theorem solution (n δ p : ℝ) (hn : 1 < n) (hp : p < 2 * n ^ (2 - δ) * Real.log n ^ 3) :
    6 * n ^ δ * Real.log n ^ 2 * p < 12 * n ^ (2 : ℝ) * Real.log n ^ 5 := by
  have hn0 : 0 < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos hn
  have hpos : 0 < 6 * n ^ δ * Real.log n ^ 2 := by positivity
  have hpow : n ^ δ * n ^ (2 - δ) = n ^ (2 : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  calc 6 * n ^ δ * Real.log n ^ 2 * p
      < 6 * n ^ δ * Real.log n ^ 2 * (2 * n ^ (2 - δ) * Real.log n ^ 3) :=
        mul_lt_mul_of_pos_left hp hpos
    _ = 12 * (n ^ δ * n ^ (2 - δ)) * Real.log n ^ 5 := by ring
    _ = 12 * n ^ (2 : ℝ) * Real.log n ^ 5 := by rw [hpow]
