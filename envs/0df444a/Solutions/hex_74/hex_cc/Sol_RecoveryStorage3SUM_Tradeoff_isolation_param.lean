-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.isolation_param
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:41:40.431488+00:00
-- url     : https://prove2.me/submissions/56ad773e-50d4-4139-ba56-158c1ab6ef5b

import Mathlib

set_option autoImplicit false

theorem solution (n δ m L c : ℝ) (K : ℕ) (hn : 0 < n) (hm : m ≤ 2 * n ^ δ * Real.log n ^ 2)
    (hL0 : 0 < L) (hL : 6 * n ^ δ * Real.log n ^ 2 ≤ L)
    (hK : c * Real.log n ≤ K * Real.log (3 / 2)) :
    1 / 3 ≤ 1 - m * (2 / L) ∧ (1 - 1 / 3 : ℝ) ^ K ≤ n ^ (-c) := by
  constructor
  · have h1 : m * (2 / L) ≤ 2 / 3 := by
      rw [mul_div_assoc', div_le_iff₀ hL0]; linarith
    linarith
  · have h23 : (1 - 1 / 3 : ℝ) = (3 / 2)⁻¹ := by norm_num
    rw [h23, inv_pow, Real.rpow_neg hn.le]
    apply inv_anti₀ (Real.rpow_pos_of_pos hn _)
    rw [← Real.exp_log (Real.rpow_pos_of_pos hn c), ← Real.exp_log (pow_pos (by norm_num : (0:ℝ) < 3 / 2) K),
      Real.log_rpow hn, Real.log_pow]
    exact Real.exp_le_exp.mpr hK
