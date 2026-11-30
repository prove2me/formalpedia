-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.attempt_cap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:26:37.634493+00:00
-- url     : https://prove2.me/submissions/34674cba-8405-4de5-8e0e-db6113be6430

import Mathlib

set_option autoImplicit false

theorem solution (n C d : ℝ) (A : ℕ) (hn : 1 < n) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hlog : C * Real.exp d ≤ Real.log n) (hA : Real.log n ≤ A) :
    (C / Real.log n) ^ A ≤ n ^ (-d) := by
  have hl : 0 < Real.log n := Real.log_pos hn
  have hn0 : 0 < n := by linarith
  have hx0 : 0 ≤ C / Real.log n := div_nonneg hC hl.le
  have hx : C / Real.log n ≤ Real.exp (-d) := by
    rw [div_le_iff₀ hl, Real.exp_neg]
    have he : 0 < Real.exp d := Real.exp_pos d
    rw [le_inv_mul_iff₀ he]
    linarith
  calc (C / Real.log n) ^ A ≤ Real.exp (-d) ^ A := pow_le_pow_left₀ hx0 hx A
    _ = Real.exp (-(d * A)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(d * Real.log n)) := by
        apply Real.exp_le_exp.mpr; nlinarith
    _ = n ^ (-d) := by rw [Real.rpow_def_of_pos hn0]; congr 1; ring
