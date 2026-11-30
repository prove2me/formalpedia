-- Prove2me | solution 1 for Auto.aux_caseOne_m1_integral_le_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:23.217078+00:00
-- url     : https://prove2.me/submissions/bf6ba81d-a4fe-4a1a-85b6-3a5cff89fb6a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_06.hex_77.Thm_Auto_aux_caseOne_m1_orientation_one
public import Theorems.hex_1c.hex_d3.Thm_Auto_aux_caseOne_m1_integrand_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (w₀ w₁ lam t₀ t₁ K : ℝ) (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (ht₀lam : t₀ ≤ lam) (hK : 0 ≤ K) (f : ℝ → ℝ)
    (hfnon : ∀ p, 0 ≤ f p)
    (hpoint : ∀ p, f p ≤ K *
      ((scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁))) :
    (∫ p : ℝ, f p) ≤ K *
      (2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₁ (Real.sqrt 2 * w₁)) := by
  have hI := aux_caseOne_m1_integrand_integrable w₀ w₁ lam t₀ t₁ hlam ht₀ ht₁
  have hmajor : Integrable (fun p : ℝ => K *
      ((scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁))) := hI.const_mul K
  have hint : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, K *
      ((scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁)) :=
    integral_mono_of_nonneg (ae_of_all _ hfnon) hmajor (ae_of_all _ hpoint)
  have hM1 := aux_caseOne_m1_orientation_one w₀ w₁ lam t₀ t₁ hlam ht₀ ht₁ ht₀lam
  calc
    (∫ p : ℝ, f p) ≤ ∫ p : ℝ, K *
        ((scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
            scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁)) := hint
    _ = K * ∫ p : ℝ,
        ((scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
            scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁)) := by
          rw [integral_const_mul]
    _ ≤ K *
        (2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) *
          scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w₀) *
            scaledBracketBumpReal (3 / 2 : ℝ) t₁ (Real.sqrt 2 * w₁)) :=
      mul_le_mul_of_nonneg_left hM1 hK
end Auto
