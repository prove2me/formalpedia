-- Prove2me | solution 1 for Auto.aux_caseOne_twoBumpIntegral_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:05.10658+00:00
-- url     : https://prove2.me/submissions/6ee0f9c1-645a-4b52-9648-5c1dd14be921

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (x₀ x₁ t₀ t₁ : ℝ)
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t₀ (x₀ - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₁ (x₁ - p)) ≤
      C_twoBumpEstimate (3 / 2) (3 / 2) *
        scaledBracketBumpReal (3 / 2 : ℝ) (max t₀ t₁) (x₀ - x₁) := by
  have hnonneg (p : ℝ) : 0 ≤
      scaledBracketBumpReal (3 / 2 : ℝ) t₀ (x₀ - p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₁ (x₁ - p) :=
    mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht₀)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht₁)
  rw [← abs_of_nonneg (integral_nonneg hnonneg)]
  by_cases h : t₀ ≤ t₁
  · have htwo := twoBumpEstimate x₁ x₀ t₁ t₀ (3 / 2 : ℝ) (3 / 2 : ℝ)
      ht₁ ht₀ h (by norm_num) (by norm_num)
    calc
      |∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t₀ (x₀ - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₁ (x₁ - p)| =
          |∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t₁ (x₁ - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₀ (x₀ - p)| := by
            congr 1
            apply integral_congr_ae
            filter_upwards [] with p
            ring
      _ ≤ C_twoBumpEstimate (3 / 2) (3 / 2) *
          scaledBracketBumpReal (min (3 / 2 : ℝ) (3 / 2 : ℝ)) t₁ (x₁ - x₀) := htwo
      _ = C_twoBumpEstimate (3 / 2) (3 / 2) *
          scaledBracketBumpReal (3 / 2 : ℝ) (max t₀ t₁) (x₀ - x₁) := by
            rw [min_self, max_eq_right h, show x₁ - x₀ = -(x₀ - x₁) by ring,
              aux_scaledBracketBumpReal_neg]
  · have h' : t₁ ≤ t₀ := le_of_not_ge h
    have htwo := twoBumpEstimate x₀ x₁ t₀ t₁ (3 / 2 : ℝ) (3 / 2 : ℝ)
      ht₀ ht₁ h' (by norm_num) (by norm_num)
    simpa [max_eq_left h'] using htwo
end Auto
