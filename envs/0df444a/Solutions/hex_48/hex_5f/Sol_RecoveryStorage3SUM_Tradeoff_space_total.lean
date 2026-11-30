-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.space_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:50:42.301187+00:00
-- url     : https://prove2.me/submissions/3703695f-cc03-490f-ad7e-985778c39b8f

import Mathlib

set_option autoImplicit false

theorem solution (n t Lp D : ℝ) (hn : 3 ≤ n) (hLp0 : 0 ≤ Lp)
    (hLp : Lp ≤ 12 * n ^ (2 : ℝ) * Real.log n ^ 5) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * n ^ (2 : ℝ) * Real.log n ^ 2) :
    Real.sqrt (Lp * D / n ^ t) + Lp / Real.sqrt (n ^ t) ≤
      17 * n ^ (2 - t / 2) * Real.log n ^ 5 := by
  have hn0 : 0 < n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  set l := Real.log n with hldef
  set m := n ^ (2 : ℝ) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hn0 _
  set s := Real.sqrt (n ^ t) with hs
  have hs_eq : s = n ^ (t / 2) := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; congr 1; ring
  have hs0 : 0 < s := by rw [hs_eq]; exact Real.rpow_pos_of_pos hn0 _
  have hmain : n ^ (2 - t / 2) = m / s := by rw [hs_eq, hm, Real.rpow_sub hn0]
  have hl0 : 0 ≤ l := by linarith
  have hl7 : l ^ 7 ≤ l ^ 10 := pow_le_pow_right₀ hl (by norm_num)
  have hprod : Lp * D ≤ (5 * m * l ^ 5) ^ 2 := by
    have h1 : Lp * D ≤ (12 * m * l ^ 5) * (2 * m * l ^ 2) :=
      mul_le_mul hLp hD hD0 (by positivity)
    have h2 : (12 * m * l ^ 5) * (2 * m * l ^ 2) = 24 * m ^ 2 * l ^ 7 := by ring
    have h3 : (5 * m * l ^ 5) ^ 2 = 25 * m ^ 2 * l ^ 10 := by ring
    have hm2 : 0 ≤ m ^ 2 := by positivity
    nlinarith
  have hsq : Real.sqrt (Lp * D) ≤ 5 * m * l ^ 5 := by
    calc Real.sqrt (Lp * D) ≤ Real.sqrt ((5 * m * l ^ 5) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 5 * m * l ^ 5 := Real.sqrt_sq (by positivity)
  have ht1 : Real.sqrt (Lp * D / n ^ t) = Real.sqrt (Lp * D) / s := by
    rw [Real.sqrt_div (mul_nonneg hLp0 hD0)]
  rw [ht1, hmain]
  have e1 : Real.sqrt (Lp * D) / s ≤ 5 * m * l ^ 5 / s := div_le_div_of_nonneg_right hsq hs0.le
  have e2 : Lp / s ≤ 12 * m * l ^ 5 / s := div_le_div_of_nonneg_right hLp hs0.le
  have e3 : 5 * m * l ^ 5 / s + 12 * m * l ^ 5 / s = 17 * (m / s) * l ^ 5 := by
    field_simp; ring
  linarith
