-- Prove2me | solution 1 for Auto.constantMeanFourScaleGaussianKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:34.161347+00:00
-- url     : https://prove2.me/submissions/916e4ae0-e70a-4258-a6c7-46fafcccf48e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_dc.hex_9e.Thm_Auto_aux_C_meanFourScaleGaussianKernel_bound
public import Theorems.hex_f4.hex_bd.Thm_Auto_aux_C_meanFourScaleGaussianKernel_two_lt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    (∀ N : ℕ, C_meanFourScaleGaussianKernel N ≤ (2 : ℝ) ^ (30 * (N + 1) ^ 3)) ∧
      C_meanFourScaleGaussianKernel 2 < (2 : ℝ) ^ 45 := by
  exact ⟨aux_C_meanFourScaleGaussianKernel_bound, aux_C_meanFourScaleGaussianKernel_two_lt⟩
end Auto
