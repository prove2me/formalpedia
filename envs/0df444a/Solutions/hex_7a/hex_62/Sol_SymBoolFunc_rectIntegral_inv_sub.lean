-- Prove2me | solution 1 for SymBoolFunc.rectIntegral_inv_sub
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:11.04425+00:00
-- url     : https://prove2.me/submissions/e203a244-aab3-48c4-9fdc-c55059626d28

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues

section

namespace SymBoolFunc

open Complex Set intervalIntegral

open scoped Interval Real

/-- `log` along a horizontal line. -/
theorem hasDerivAt_log_horiz {b : ℂ} {t : ℝ} (h : ((t : ℂ) + b) ∈ slitPlane) :
    HasDerivAt (fun s : ℝ ↦ Complex.log ((s : ℂ) + b)) ((t : ℂ) + b)⁻¹ t := by
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.log (w + b)) ((t : ℂ) + b)⁻¹ (t : ℂ) := by
    have := (Complex.hasDerivAt_log h).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).add_const b)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

/-- `log` along a vertical line. -/
theorem hasDerivAt_log_vert {b : ℂ} {t : ℝ} (h : ((t : ℂ) * I + b) ∈ slitPlane) :
    HasDerivAt (fun s : ℝ ↦ Complex.log ((s : ℂ) * I + b)) (I * ((t : ℂ) * I + b)⁻¹) t := by
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.log (w * I + b)) (I * ((t : ℂ) * I + b)⁻¹) (t : ℂ) := by
    have := (Complex.hasDerivAt_log h).comp (t : ℂ)
      (((hasDerivAt_id (t : ℂ)).mul_const I).add_const b)
    simpa [Function.comp_def, mul_comm] using this
  exact h1.comp_ofReal

/-- `log (-·)` along a vertical line. -/
theorem hasDerivAt_log_neg_vert {b : ℂ} {t : ℝ} (h : -((t : ℂ) * I + b) ∈ slitPlane) :
    HasDerivAt (fun s : ℝ ↦ Complex.log (-((s : ℂ) * I + b))) (I * ((t : ℂ) * I + b)⁻¹) t := by
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.log (-(w * I + b))) (I * ((t : ℂ) * I + b)⁻¹)
      (t : ℂ) := by
    have := (Complex.hasDerivAt_log h).comp (t : ℂ)
      ((((hasDerivAt_id (t : ℂ)).mul_const I).add_const b).neg)
    simp only [Function.comp_def, id_eq, one_mul] at this
    convert this using 1 <;> try with_reducible_and_instances rfl
    rw [inv_neg]; ring
  exact h1.comp_ofReal

theorem log_sub_log_neg_of_im_pos {w : ℂ} (h : 0 < w.im) :
    Complex.log w - Complex.log (-w) = π * I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]

theorem log_sub_log_neg_of_im_neg {w : ℂ} (h : w.im < 0) :
    Complex.log w - Complex.log (-w) = -(π * I) := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

theorem mem_slitPlane_of_im_ne {w : ℂ} (h : w.im ≠ 0) : w ∈ slitPlane := Or.inr h

theorem mem_slitPlane_of_re_pos {w : ℂ} (h : 0 < w.re) : w ∈ slitPlane := Or.inl h

/-- `∮_{∂R} (ζ - c)⁻¹ dζ = 2πi` for `c` inside the rectangle. -/
theorem rectIntegral_inv_sub__sol {z w c : ℂ} (h1 : z.re < c.re) (h2 : c.re < w.re) (h3 : z.im < c.im)
    (h4 : c.im < w.im) : rectIntegral (fun ζ ↦ (ζ - c)⁻¹) z w = 2 * π * I := by
  -- the bottom edge, in the lower half plane
  have hB : (∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - c)⁻¹) =
      Complex.log (w.re + (z.im * I - c)) - Complex.log (z.re + (z.im * I - c)) := by
    refine integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ Complex.log ((s : ℂ) + (z.im * I - c))) (fun t _ ↦ ?_) ?_
    · have h := hasDerivAt_log_horiz (b := z.im * I - c) (t := t)
        (mem_slitPlane_of_im_ne (by simp; linarith))
      simpa [add_sub_assoc] using h
    · apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.inv₀ (by fun_prop) fun t _ h ↦ ?_
      have := congrArg Complex.im h; simp at this; linarith
  -- the top edge, in the upper half plane
  have hT : (∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - c)⁻¹) =
      Complex.log (w.re + (w.im * I - c)) - Complex.log (z.re + (w.im * I - c)) := by
    refine integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ Complex.log ((s : ℂ) + (w.im * I - c))) (fun t _ ↦ ?_) ?_
    · have h := hasDerivAt_log_horiz (b := w.im * I - c) (t := t)
        (mem_slitPlane_of_im_ne (by simp; linarith))
      simpa [add_sub_assoc] using h
    · apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.inv₀ (by fun_prop) fun t _ h ↦ ?_
      have := congrArg Complex.im h; simp at this; linarith
  -- the right edge, in the right half plane
  have hR : I * (∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + y * I - c)⁻¹) =
      Complex.log (w.im * I + (w.re - c)) - Complex.log (z.im * I + (w.re - c)) := by
    have h : (∫ y : ℝ in z.im..w.im, I * ((w.re : ℂ) + y * I - c)⁻¹) =
        Complex.log (w.im * I + (w.re - c)) - Complex.log (z.im * I + (w.re - c)) := by
      refine integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Complex.log ((s : ℂ) * I + (w.re - c))) (fun t _ ↦ ?_) ?_
      · have h := hasDerivAt_log_vert (b := w.re - c) (t := t)
          (mem_slitPlane_of_re_pos (by simp; linarith))
        convert h using 2 <;> try with_reducible_and_instances rfl
        ring
      · apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop) fun t _ h ↦ ?_)
        have := congrArg Complex.re h; simp at this; linarith
    rw [← h, intervalIntegral.integral_const_mul]
  -- the left edge, in the left half plane: use `log (-·)`
  have hL : I * (∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + y * I - c)⁻¹) =
      Complex.log (-(w.im * I + (z.re - c))) - Complex.log (-(z.im * I + (z.re - c))) := by
    have h : (∫ y : ℝ in z.im..w.im, I * ((z.re : ℂ) + y * I - c)⁻¹) =
        Complex.log (-(w.im * I + (z.re - c))) - Complex.log (-(z.im * I + (z.re - c))) := by
      refine integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Complex.log (-((s : ℂ) * I + (z.re - c)))) (fun t _ ↦ ?_) ?_
      · have h := hasDerivAt_log_neg_vert (b := z.re - c) (t := t)
          (mem_slitPlane_of_re_pos (by simp; linarith))
        convert h using 2 <;> try with_reducible_and_instances rfl
        ring
      · apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop) fun t _ h ↦ ?_)
        have := congrArg Complex.re h; simp at this; linarith
    rw [← h, intervalIntegral.integral_const_mul]
  have hfun : ∀ x : ℂ, (fun ζ ↦ (ζ - c)⁻¹) x = (x - c)⁻¹ := fun _ ↦ rfl
  simp only [rectIntegral]
  have e1 : ∀ x : ℝ, ((x : ℂ) + z.im * I - c) = (x : ℂ) + z.im * I - c := fun _ ↦ rfl
  rw [show (∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - c)⁻¹) = _ from hB, hT, hR, hL]
  set p₁₁ : ℂ := z.re + (z.im * I - c) with hp₁₁
  set p₁₂ : ℂ := z.re + (w.im * I - c) with hp₁₂
  have hq1 : z.im * I + (z.re - c) = p₁₁ := by rw [hp₁₁]; ring
  have hq2 : w.im * I + (z.re - c) = p₁₂ := by rw [hp₁₂]; ring
  have hq3 : w.im * I + (w.re - c) = w.re + (w.im * I - c) := by ring
  have hq4 : z.im * I + (w.re - c) = w.re + (z.im * I - c) := by ring
  rw [hq1, hq2, hq3, hq4]
  have h12 := log_sub_log_neg_of_im_pos (w := p₁₂) (by rw [hp₁₂]; simp; linarith)
  have h11 := log_sub_log_neg_of_im_neg (w := p₁₁) (by rw [hp₁₁]; simp; linarith)
  linear_combination h12 - h11

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.rectIntegral_inv_sub__sol := @SymBoolFunc.rectIntegral_inv_sub__sol
