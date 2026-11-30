-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_inverseRho_scaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:59.717169+00:00
-- url     : https://prove2.me/submissions/d0e9c9d7-7bdc-4931-abf1-b626a6d31bf7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_92.hex_a6.Thm_Auto_aux_inverseFourier_comp_mul_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r x : ℝ) (hr : 0 < r) :
    FourierTransformInv.fourierInv
        (fun ξ : ℝ => aux_sqrtGaussianFrequencyProfile (r * ξ)) x =
      (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * x) := by
  rw [aux_inverseFourier_comp_mul_pos aux_sqrtGaussianFrequencyProfile r x hr]
  rfl
end Auto
