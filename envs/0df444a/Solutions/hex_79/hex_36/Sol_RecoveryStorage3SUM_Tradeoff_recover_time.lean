-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.recover_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:21:36.227062+00:00
-- url     : https://prove2.me/submissions/8794bf1b-b900-4a56-bc6d-373f9329a943

import Mathlib

set_option autoImplicit false

theorem solution (n δ t cJ cK q : ℝ) (hn : 3 ≤ n) (ht : 0 ≤ t) (hcJ : 0 ≤ cJ) (hcK : 0 ≤ cK)
    (hq : 0 ≤ q) :
    q * n * (cJ * Real.log n) *
        (cK * Real.log n * (6 * n ^ δ * Real.log n ^ 2) * n ^ t + 6 * n ^ δ * Real.log n ^ 2) ≤
      6 * q * cJ * (cK + 1) * n ^ (1 + δ + t) * Real.log n ^ 4 := by
  have hn0 : 0 < n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  have hx : 0 < n ^ δ := Real.rpow_pos_of_pos hn0 δ
  have hy : 1 ≤ n ^ t := Real.one_le_rpow (by linarith) ht
  have hpow : n ^ (1 + δ + t) = n * n ^ δ * n ^ t := by
    rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_one]
  rw [hpow]
  set l := Real.log n
  set x := n ^ δ
  set y := n ^ t
  have hF : 0 ≤ 6 * q * cJ * n * x * l ^ 3 := by positivity
  have hly : 1 ≤ l * y := by nlinarith
  have key : 6 * q * cJ * n * x * l ^ 3 * (cK * l * y + 1) ≤
      6 * q * cJ * n * x * l ^ 3 * (cK * l * y + l * y) :=
    mul_le_mul_of_nonneg_left (by linarith) hF
  calc q * n * (cJ * l) * (cK * l * (6 * x * l ^ 2) * y + 6 * x * l ^ 2)
      = 6 * q * cJ * n * x * l ^ 3 * (cK * l * y + 1) := by ring
    _ ≤ 6 * q * cJ * n * x * l ^ 3 * (cK * l * y + l * y) := key
    _ = 6 * q * cJ * (cK + 1) * (n * x * y) * l ^ 4 := by ring
