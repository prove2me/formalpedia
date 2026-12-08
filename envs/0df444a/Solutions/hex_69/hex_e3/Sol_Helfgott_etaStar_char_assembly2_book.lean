-- Prove2me | solution 1 for Helfgott.etaStar_char_assembly2_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T15:06:39.986478+00:00
-- url     : https://prove2.me/submissions/23e7ec24-c3d9-4a34-8516-7ff044667ae5

import Mathlib.Tactic
open scoped BigOperators

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x) (y : ℝ)
    (hy : y = x / 49)
    (q : ℕ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (M : ℂ) (E D : ℝ)
    (hMdiv : ‖M‖ / q.totient ≤ 0.01125 * y)
    (hE : E ≤ (1.4874e-6 + 1e-17) * y)
    (hD : D ≤ 2e-9 * y)
    (hD0 : 0 ≤ D) (hE0 : 0 ≤ E) (hy0 : 0 < y) :
    D + ‖M‖ / q.totient + Real.sqrt q * (E + D) ≤ 0.0121 * (x / 49) := by
  have hsqrt : Real.sqrt q ≤ Real.sqrt 300000 := Real.sqrt_le_sqrt (by exact_mod_cast hqle)
  have hsq0 : (0 : ℝ) ≤ Real.sqrt q := Real.sqrt_nonneg q
  have h548 : Real.sqrt 300000 ≤ 548 := by
    have h1 : (300000 : ℝ) ≤ 548 * 548 := by norm_num
    have h2 : Real.sqrt 300000 ≤ Real.sqrt (548 * 548) := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 548)] at h2
  have hsqE : (548 : ℝ) * (1.4874e-6 + 1e-17) ≤ 8.16e-4 := by norm_num
  have hsqD : (548 : ℝ) * 2e-9 ≤ 1.1e-6 := by norm_num
  have hqE : Real.sqrt q * E ≤ 548 * (1.4874e-6 + 1e-17) * y := by
    have h1 : Real.sqrt q * E ≤ Real.sqrt 300000 * E :=
      mul_le_mul_of_nonneg_right hsqrt hE0
    have h3 : Real.sqrt 300000 * E ≤ 548 * E :=
      mul_le_mul_of_nonneg_right h548 hE0
    nlinarith [h1, h3, hE, mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 548)]
  have hqD : Real.sqrt q * D ≤ 548 * 2e-9 * y := by
    have h1 : Real.sqrt q * D ≤ Real.sqrt 300000 * D :=
      mul_le_mul_of_nonneg_right hsqrt hD0
    have h3 : Real.sqrt 300000 * D ≤ 548 * D :=
      mul_le_mul_of_nonneg_right h548 hD0
    nlinarith [h1, h3, hD, mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 548)]
  have hxy : x / 49 = y := hy.symm
  have htot : (8.16e-4 : ℝ) + 1.1e-6 + 2e-9 + 0.01125 ≤ 0.0121 := by norm_num
  rw [hxy]
  have hqEm : 548 * (1.4874e-6 + 1e-17) * y ≤ 8.16e-4 * y :=
    mul_le_mul_of_nonneg_right hsqE hy0.le
  have hqDm : 548 * 2e-9 * y ≤ 1.1e-6 * y :=
    mul_le_mul_of_nonneg_right hsqD hy0.le
  linarith