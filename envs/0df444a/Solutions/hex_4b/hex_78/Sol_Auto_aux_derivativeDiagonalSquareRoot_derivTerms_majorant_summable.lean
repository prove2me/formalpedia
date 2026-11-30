-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_derivTerms_majorant_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:42:31.165332+00:00
-- url     : https://prove2.me/submissions/a1cdfb42-ee00-43ba-bf15-e7c87485d281

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_0a.hex_44.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_summable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) : Summable
    (fun n : ℕ => C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 *
      aux_sqrtGaussianCoefficient n) :=
  aux_derivativeDiagonalSquareRoot_coefficient_summable.mul_left
    (C_gaussianBumpDecay 1 2 * bracketBump x ^ 2)
end Auto
