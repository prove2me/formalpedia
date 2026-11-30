-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.whp_partitions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:22:35.713259+00:00
-- url     : https://prove2.me/submissions/7f788ec4-0c18-4fbd-b8b5-8ab180959d67

import Mathlib
set_option autoImplicit false
theorem solution (n C : ℝ) (K : ℕ) (hn : 0 < n) (hK : C * Real.log n ≤ K * Real.log (3 / 2)) :
    (2 / 3 : ℝ) ^ K ≤ n ^ (-C) := by
  calc (2 / 3 : ℝ) ^ K = Real.exp (-(K * Real.log (3 / 2))) := by
        rw [Real.exp_neg, ← Real.log_rpow (by norm_num), Real.exp_log (by positivity),
          Real.rpow_natCast, ← inv_pow]
        norm_num
    _ ≤ Real.exp (-(C * Real.log n)) := Real.exp_le_exp.mpr (by linarith)
    _ = n ^ (-C) := by
        rw [Real.rpow_def_of_pos hn]; ring_nf
