-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_coefficient_tsum_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:22.335278+00:00
-- url     : https://prove2.me/submissions/fcbf3cbe-4300-4f65-8e68-42faa7f9470d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_74.hex_74.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_partialSum_le_one
public import Theorems.hex_4d.hex_36.Thm_Auto_aux_sqrtGaussianCoefficient_nonneg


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
    ∑' n, aux_sqrtGaussianCoefficient n ≤ 1 := by
  exact Real.tsum_le_of_sum_range_le aux_sqrtGaussianCoefficient_nonneg
    aux_derivativeDiagonalSquareRoot_coefficient_partialSum_le_one
end Auto
