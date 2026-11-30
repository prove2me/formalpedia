-- Prove2me | solution 1 for Auto.aux_leftBumpOne_logarithmic_setIntegral_rescale
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:47:58.628145+00:00
-- url     : https://prove2.me/submissions/9a0281fc-585e-40c7-993f-42fc1c3b734d

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(a : ℝ) (ha : 0 < a)
    (g : ℝ → ℝ) :
    (∫ t : ℝ in Set.Icc a (a * 2), |g t| ^ 2 * t⁻¹) =
      ∫ t : ℝ in Set.Icc 1 2, |g (a * t)| ^ 2 * t⁻¹ := by
  have h1 : (∫ t : ℝ in Set.Icc a (a * 2), |g t| ^ 2 * t⁻¹) = ∫ t in a..(a * 2), |g t| ^ 2 * t⁻¹ := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have h2 : (∫ t : ℝ in Set.Icc 1 2, |g (a * t)| ^ 2 * t⁻¹) = ∫ t in (1:ℝ)..2, |g (a * t)| ^ 2 * t⁻¹ := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
  rw [h1, h2]
  have h3 : (∫ t in (1:ℝ)..2, |g (a * t)| ^ 2 * t⁻¹) = ∫ t in (1:ℝ)..2, a * ((fun s => |g s| ^ 2 * s⁻¹) (a * t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 < t := by
      rw [Set.uIcc_of_le (by norm_num)] at ht; linarith [ht.1]
    simp only
    field_simp
  rw [h3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun s => |g s| ^ 2 * s⁻¹) (c := a) ha.ne']
  simp only [smul_eq_mul, mul_one]
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
