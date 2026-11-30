-- Prove2me | solution 1 for Auto.aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:55:04.178922+00:00
-- url     : https://prove2.me/submissions/9036cbdc-2078-4f64-ace3-8d121f7c6b25

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    0 ≤ C_hKernelDerivativeEstimateGaussianDomination := by
  have hgaussian (m N : ℕ) : 0 ≤ C_gaussianBumpDecay m N := by
    exact aux_C_gaussianBumpDecay_nonneg m N
  have hdiagonal : 0 ≤ C_diagonalSquareRoot 2 := by
    unfold C_diagonalSquareRoot
    exact mul_nonneg (Real.sqrt_nonneg _)
      (le_trans (hgaussian 0 2) (le_max_left _ _))
  have hderivative : 0 ≤ C_derivativeDiagonalSquareRoot 2 := by
    unfold C_derivativeDiagonalSquareRoot
    exact mul_nonneg (by norm_num)
      (le_trans (hgaussian 1 2) (le_max_left _ _))
  unfold C_hKernelDerivativeEstimateGaussianDomination
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hdiagonal) hderivative)
    (mul_nonneg (mul_nonneg (by norm_num) (hgaussian 0 2)) (hgaussian 1 2))
end Auto
