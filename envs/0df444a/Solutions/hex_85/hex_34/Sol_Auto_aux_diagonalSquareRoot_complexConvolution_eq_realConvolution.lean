-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_complexConvolution_eq_realConvolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:59.086297+00:00
-- url     : https://prove2.me/submissions/c9412989-4f04-4739-a5e6-da71a8982593

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_95.hex_b7.Thm_Auto_aux_diagonalSquareRoot_rhoScale_complex

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (a r x : ℝ) :
    ((fun y : ℝ => (gaussianRescale a y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      fun y : ℝ => (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * y)) x =
      (∫ y : ℝ, gaussianRescale a (x - y) * aux_diagonalSquareRoot_rhoScale r y : ℝ) := by
  rw [convolution_eq_swap]
  change (∫ y : ℝ, (gaussianRescale a (x - y) : ℂ) *
      ((r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * y))) = _
  rw [show (fun y : ℝ => (gaussianRescale a (x - y) : ℂ) *
      ((r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * y))) =
      (fun y : ℝ =>
        ((gaussianRescale a (x - y) * aux_diagonalSquareRoot_rhoScale r y : ℝ) : ℂ)) by
        ext y
        rw [aux_diagonalSquareRoot_rhoScale_complex]
        norm_cast]
  exact integral_ofReal
end Auto
