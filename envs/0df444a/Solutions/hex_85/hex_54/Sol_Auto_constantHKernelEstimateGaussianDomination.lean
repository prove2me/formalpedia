-- Prove2me | solution 1 for Auto.constantHKernelEstimateGaussianDomination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:24:04.136313+00:00
-- url     : https://prove2.me/submissions/e519c761-b360-4c3c-9cac-d472e7a70aac

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_ca.hex_9e.Thm_Auto_aux_constantDiagonalSquareRoot_two


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    C_hKernelEstimateGaussianDomination = 51 ^ 2 * 2 ^ 15 + 12 ^ 2 ∧
      C_hKernelEstimateGaussianDomination < 2 ^ 27 := by
  have hgaussian : C_gaussianBumpDecay 0 2 = 12 := by
    norm_num [C_gaussianBumpDecay]
  have hsqrt : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
  constructor
  · rw [C_hKernelEstimateGaussianDomination, aux_constantDiagonalSquareRoot_two, hgaussian]
    ring_nf
    rw [hsqrt]
    norm_num
  · rw [C_hKernelEstimateGaussianDomination, aux_constantDiagonalSquareRoot_two, hgaussian]
    ring_nf
    rw [hsqrt]
    norm_num
end Auto
