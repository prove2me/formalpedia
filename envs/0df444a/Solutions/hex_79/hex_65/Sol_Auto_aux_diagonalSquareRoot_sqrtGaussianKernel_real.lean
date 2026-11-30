-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_sqrtGaussianKernel_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:20:18.948735+00:00
-- url     : https://prove2.me/submissions/07d12426-f89d-4d1a-88d4-1e7a188bc5c1

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_31.hex_69.Thm_Auto_aux_diagonalSquareRoot_inverseFourier_real_of_even
public import Theorems.hex_45.hex_80.Thm_Auto_aux_sqrtGaussianFrequencyProfile_integrable_real


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    aux_sqrtGaussianKernel x = (aux_sqrtGaussianDecayKernel x : ℂ) := by
  apply Complex.ext
  · simp [aux_sqrtGaussianDecayKernel]
  · change (aux_sqrtGaussianKernel x).im = 0
    apply aux_diagonalSquareRoot_inverseFourier_real_of_even
      (fun ξ : ℝ => 1 - sqrtOneMinusGaussian ξ)
      aux_sqrtGaussianFrequencyProfile_integrable_real
    intro ξ
    simp [sqrtOneMinusGaussian, Auto.gaussian]
end Auto
