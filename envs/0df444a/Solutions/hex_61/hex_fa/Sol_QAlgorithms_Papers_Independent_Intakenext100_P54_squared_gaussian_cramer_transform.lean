-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.squared_gaussian_cramer_transform
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:38.455528+00:00
-- url     : https://prove2.me/submissions/30130016-d27a-496a-b75a-702bb7635add

import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GaussianEnergy
/-- Log-MGF of a Gaussian square normalized by twice its variance. -/
theorem halfSquare_mgf (v : ℝ≥0) (hv : 0 < v) (t : ℝ) (ht : t < 1) :
    (∫ x : ℝ, exp (t * (x^2 / (2*v))) ∂gaussianReal 0 v) = exp (-log (1-t)/2) := by
  have h : (0:ℝ) < v := hv
  have h' : 0 < 1-t := by linarith
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  simp only [gaussianPDFReal, sub_zero, smul_eq_mul, mul_assoc, ← exp_add]
  simp_rw [show ∀ x : ℝ, -x^2 / (2*v) + t * (x^2/(2*v)) = -((1-t)/(2*v))*x^2 by intro x; ring]
  rw [integral_const_mul, integral_gaussian,
      show π / ((1-t)/(2*v)) = (2*π*v)/(1-t) by field_simp,
      sqrt_div (by positivity)]
  rw [show -log (1-t)/2 = -log (sqrt (1-t)) by rw [log_sqrt h'.le]; ring, exp_neg, exp_log (sqrt_pos.mpr h')]
  field_simp
end GaussianEnergy

open QAlgorithms.Papers.Independent.Intakenext100.P54

private noncomputable def L (v : ℝ≥0) (y : ℝ) := momentLog
  (∫⁻ t : ℝ, ENNReal.ofReal (exp (y*t^2)) ∂gaussianReal 0 v)

private theorem L_finite (v : ℝ≥0) (hv : 0 < v) (y : ℝ) (hy : 2*(v:ℝ)*y < 1) :
    L v y = ((-log (1-2*(v:ℝ)*y)/2 : ℝ) : EReal) := by
  have hh : (0:ℝ) < v := hv
  have h := GaussianEnergy.halfSquare_mgf v hv _ hy
  simp_rw [show ∀ t : ℝ, 2*(v:ℝ)*y * (t^2/(2*v)) = y*t^2 by intro t; field_simp] at h
  have hi : Integrable (fun t : ℝ => exp (y*t^2)) (gaussianReal 0 v) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact (exp_ne_zero _) h.symm
  rw [L, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le), h]
  simp [momentLog, ENNReal.ofReal_eq_zero, not_le.mpr (exp_pos _), ENNReal.toReal_ofReal (exp_pos _).le]

private theorem L_infinite (v : ℝ≥0) (hv : 0 < v) (y : ℝ) (hy : 1 ≤ 2*(v:ℝ)*y) :
    L v y = ⊤ := by
  have hh : (0:ℝ) < v := hv
  suffices h : (∫⁻ t : ℝ, ENNReal.ofReal (exp (y*t^2)) ∂gaussianReal 0 v) = ⊤ by simp [L,h,momentLog]
  by_contra hn
  have hi : Integrable (fun t : ℝ => exp (y*t^2)) (gaussianReal 0 v) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => (exp_pos (y*t^2)).le)).mpr (lt_top_iff_ne_top.mpr hn)⟩
  have hy0 : 0 ≤ y := by by_contra! hn; nlinarith [mul_neg_of_pos_of_neg hh hn]
  have h1 : 1 ≤ ∫ t : ℝ, exp (y*t^2) ∂gaussianReal 0 v := by
    simpa using integral_mono (integrable_const (1:ℝ)) hi (fun t => one_le_exp (mul_nonneg hy0 (sq_nonneg _)))
  rw [integral_gaussianReal_eq_integral_smul hv.ne'] at h1
  simp only [gaussianPDFReal, sub_zero, smul_eq_mul, mul_assoc, ← exp_add] at h1
  simp_rw [show ∀ t : ℝ, -t^2/(2*v)+y*t^2 = -((1-2*(v:ℝ)*y)/(2*v))*t^2 by intro t; field_simp; ring] at h1
  rw [integral_const_mul, integral_gaussian, sqrt_eq_zero_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos pi_pos.le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))), mul_zero] at h1
  linarith

theorem solution (s2 : ℝ≥0) (hs : 0 < s2) (x : ℝ) :
    squaredGaussianRate s2 x =
      if 0 < x then (((x / s2 - 1 - Real.log (x / s2)) / 2 : ℝ) : EReal) else ⊤ := by
  have hv : (0:ℝ) < s2 := hs
  let v : ℝ := s2
  change (⨆ y : ℝ, ((y*x:ℝ):EReal) - L s2 y) = _
  split_ifs with hx
  · let u := x/v
    have hu : 0 < u := div_pos hx hv
    have huv : x = u*v := by dsimp [u,v]; field_simp
    apply le_antisymm
    · apply iSup_le
      intro y
      by_cases hy : 2*v*y < 1
      · rw [L_finite s2 hs y hy, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hz : 0 < 1-2*v*y := by linarith
        have hh := log_le_sub_one_of_pos (mul_pos hu hz)
        rw [log_mul hu.ne' hz.ne'] at hh
        change y*x - -log (1-2*v*y)/2 ≤ (u-1-log u)/2
        rw [huv]
        linarith
      · rw [L_infinite s2 hs y (le_of_not_gt hy), EReal.sub_top]; exact bot_le
    · let y := (1-u⁻¹)/(2*v)
      have he : 2*v*y = 1-u⁻¹ := by dsimp [y]; field_simp [show v ≠ 0 from hv.ne',hu.ne']
      have hy : 2*v*y < 1 := by rw [he]; linarith [inv_pos.mpr hu]
      refine le_trans ?_ (le_iSup (fun t : ℝ => ((t*x:ℝ):EReal) - L s2 t) y)
      rw [L_finite s2 hs y hy, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      change (u-1-log u)/2 ≤ y*x - -log (1-2*v*y)/2
      rw [he, sub_sub_cancel, log_inv, huv]
      dsimp only [y]
      have hv' : v ≠ 0 := hv.ne'
      field_simp [hu.ne', hv'] <;> nlinarith
  · apply (EReal.eq_top_iff_forall_lt _).mpr
    intro z
    let b := exp (2*(|z|+1))
    have hb : 1 ≤ b := one_le_exp (by positivity)
    let y := (1-b)/(2*v)
    have hv' : v ≠ 0 := hv.ne'
    have he : 2*v*y = 1-b := by dsimp [y]; field_simp
    have hy : 2*v*y < 1 := by rw [he]; linarith
    refine lt_of_lt_of_le ?_ (le_iSup (fun t : ℝ => ((t*x:ℝ):EReal) - L s2 t) y)
    rw [L_finite s2 hs y hy, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    change z < y*x - -log (1-2*v*y)/2
    rw [he, sub_sub_cancel, show log b = _ from log_exp _]
    have hneg : y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [v]; positivity)
    linarith [mul_nonneg_of_nonpos_of_nonpos hneg (le_of_not_gt hx), le_abs_self z]
