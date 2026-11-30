-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.whp_runs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:03:28.107605+00:00
-- url     : https://prove2.me/submissions/67e65643-adcb-49fa-823d-b86ed720ec6f

import Mathlib
set_option autoImplicit false
theorem solution (n q C : ℝ) (J : ℕ) (hn : 0 < n) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 16)
    (hJ : C * Real.log n ≤ J * Real.log 2) :
    (2 * Real.sqrt q) ^ J ≤ n ^ (-C) := by
  have hs : Real.sqrt q ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hq
  have h2 : 2 * Real.sqrt q ≤ 1 / 2 := by linarith
  have h0 : 0 ≤ 2 * Real.sqrt q := by positivity
  calc (2 * Real.sqrt q) ^ J ≤ (1 / 2 : ℝ) ^ J := pow_le_pow_left₀ h0 h2 J
    _ = Real.exp (-(J * Real.log 2)) := by
        rw [Real.exp_neg, ← Real.log_rpow (by norm_num), Real.exp_log (by positivity),
          Real.rpow_natCast, one_div, inv_pow]
    _ ≤ Real.exp (-(C * Real.log n)) := Real.exp_le_exp.mpr (by linarith)
    _ = n ^ (-C) := by
        rw [Real.rpow_def_of_pos hn]; ring_nf
