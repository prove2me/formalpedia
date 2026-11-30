-- Prove2me | solution 1 for Auto.aux_caseOne_meanFour_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:59:20.140538+00:00
-- url     : https://prove2.me/submissions/b83c6ae3-c3b8-45b4-b0d1-97e323436d14

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    0 ≤ C_meanFourScaleGaussianKernel 2 := by
  have hK : 0 ≤ C_meanValueBumpEstimate 2 := by
    unfold C_meanValueBumpEstimate
    positivity
  have hM : 0 ≤ aux_maxUpTo C_gaussianBumpEstimate 2 :=
    (aux_C_gaussianBumpEstimate_nonneg 0).trans
      (aux_le_maxUpTo C_gaussianBumpEstimate (Nat.zero_le _))
  have hT : 0 ≤ aux_maxUpTo
      (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) 2 := by
    have hzero : 0 ≤ (2 : ℝ) ^ 0 * C_secondGaussianEstimate 0 := by
      simpa using aux_C_secondGaussianEstimate_nonneg 0
    exact hzero.trans
      (aux_le_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l)
        (Nat.zero_le _))
  unfold C_meanFourScaleGaussianKernel
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hK) hM)
    (mul_nonneg (mul_nonneg (by norm_num) hK) hT)
end Auto
