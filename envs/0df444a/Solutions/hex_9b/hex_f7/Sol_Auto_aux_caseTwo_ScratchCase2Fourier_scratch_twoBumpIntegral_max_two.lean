-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_twoBumpIntegral_max_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:33:49.105744+00:00
-- url     : https://prove2.me/submissions/f0c15e43-2294-4fed-8638-01dcf8e06e18

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg
public import Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (x₀ x₁ s₀ s₁ : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    (∫ p : ℝ, scaledBracketBump 2 s₀ (x₀ - p) *
      scaledBracketBump 2 s₁ (x₁ - p)) ≤
      C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max s₀ s₁) (x₀ - x₁) := by
  have hnon (p : ℝ) : 0 ≤
      scaledBracketBump 2 s₀ (x₀ - p) * scaledBracketBump 2 s₁ (x₁ - p) :=
    mul_nonneg (aux_scaledBracketBump_nonneg 2 hs₀ _)
      (aux_scaledBracketBump_nonneg 2 hs₁ _)
  rw [← abs_of_nonneg (integral_nonneg hnon)]
  by_cases h : s₀ ≤ s₁
  · have htwo := twoBumpEstimate x₁ x₀ s₁ s₀ 2 2 hs₁ hs₀ h
      (by norm_num) (by norm_num)
    calc
      |∫ p : ℝ, scaledBracketBump 2 s₀ (x₀ - p) *
          scaledBracketBump 2 s₁ (x₁ - p)| =
          |∫ p : ℝ, scaledBracketBumpReal 2 s₁ (x₁ - p) *
            scaledBracketBumpReal 2 s₀ (x₀ - p)| := by
              congr 1
              apply integral_congr_ae
              filter_upwards [] with p
              rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq,
                aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
              ring
      _ ≤ C_twoBumpEstimate 2 2 *
          scaledBracketBumpReal (min 2 2) s₁ (x₁ - x₀) := htwo
      _ = C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max s₀ s₁) (x₀ - x₁) := by
            rw [min_self, max_eq_right h,
              show x₁ - x₀ = -(x₀ - x₁) by ring, aux_scaledBracketBumpReal_neg,
              aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
  · have h' : s₁ ≤ s₀ := le_of_not_ge h
    have htwo := twoBumpEstimate x₀ x₁ s₀ s₁ 2 2 hs₀ hs₁ h'
      (by norm_num) (by norm_num)
    calc
      |∫ p : ℝ, scaledBracketBump 2 s₀ (x₀ - p) *
          scaledBracketBump 2 s₁ (x₁ - p)| =
          |∫ p : ℝ, scaledBracketBumpReal 2 s₀ (x₀ - p) *
            scaledBracketBumpReal 2 s₁ (x₁ - p)| := by
              congr 1
              apply integral_congr_ae
              filter_upwards [] with p
              rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq,
                aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
      _ ≤ C_twoBumpEstimate 2 2 *
          scaledBracketBumpReal (min 2 2) s₀ (x₀ - x₁) := htwo
      _ = C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max s₀ s₁) (x₀ - x₁) := by
            rw [min_self, max_eq_left h', aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
end Auto.aux_caseTwo.ScratchCase2Fourier
