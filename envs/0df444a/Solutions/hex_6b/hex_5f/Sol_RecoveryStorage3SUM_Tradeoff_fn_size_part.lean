-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.fn_size_part
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:02.979886+00:00
-- url     : https://prove2.me/submissions/e49e9022-8005-4361-84a7-ea1e38ffe047

import Mathlib

set_option autoImplicit false

theorem solution (p T D q : ℝ) (hp : 0 < p) (hT : 0 < T) (hD : 0 ≤ D) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / p + D / (4 * p ^ 2)) :
    Real.sqrt ((2 * p) ^ 3 * q / T) ≤ 2 * Real.sqrt (p * D / T) + 3 * p / Real.sqrt T := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have h1 : (2 * p) ^ 3 * q / T ≤ 8 * p ^ 2 / T + 2 * (p * D / T) := by
    have : (2 * p) ^ 3 * q ≤ (2 * p) ^ 3 * (1 / p + D / (4 * p ^ 2)) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 : (2 * p) ^ 3 * (1 / p + D / (4 * p ^ 2)) = 8 * p ^ 2 + 2 * (p * D) := by
      field_simp; ring
    rw [show 8 * p ^ 2 / T + 2 * (p * D / T) = (8 * p ^ 2 + 2 * (p * D)) / T by ring]
    exact div_le_div_of_nonneg_right (h2 ▸ this) hT.le
  have hA : 0 ≤ 8 * p ^ 2 / T := by positivity
  have hB : 0 ≤ 2 * (p * D / T) := by positivity
  have hsub : Real.sqrt (8 * p ^ 2 / T + 2 * (p * D / T)) ≤
      Real.sqrt (8 * p ^ 2 / T) + Real.sqrt (2 * (p * D / T)) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sqrt_nonneg (8 * p ^ 2 / T),
      Real.sqrt_nonneg (2 * (p * D / T))]
  have e1 : Real.sqrt (8 * p ^ 2 / T) ≤ 3 * p / Real.sqrt T := by
    rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hT.le]
    apply div_le_div_of_nonneg_right _ hT.le
    nlinarith
  have e2 : Real.sqrt (2 * (p * D / T)) ≤ 2 * Real.sqrt (p * D / T) := by
    rw [Real.sqrt_mul (by norm_num)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc Real.sqrt ((2 * p) ^ 3 * q / T) ≤ Real.sqrt (8 * p ^ 2 / T + 2 * (p * D / T)) :=
        Real.sqrt_le_sqrt h1
    _ ≤ _ := hsub
    _ ≤ 2 * Real.sqrt (p * D / T) + 3 * p / Real.sqrt T := by linarith
