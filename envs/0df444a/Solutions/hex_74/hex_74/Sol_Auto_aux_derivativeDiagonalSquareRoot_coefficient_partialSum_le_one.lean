-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_coefficient_partialSum_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:30:58.540914+00:00
-- url     : https://prove2.me/submissions/3025a645-338e-4fb6-91ea-33f55953f201

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_49.hex_0f.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_partialSum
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
theorem _root_.solution (n : ℕ) :
    ∑ i ∈ Finset.range n, aux_sqrtGaussianCoefficient i ≤ 1 := by
  rw [aux_derivativeDiagonalSquareRoot_coefficient_partialSum]
  have hc : 0 ≤ aux_sqrtGaussianCoefficient n :=
    aux_sqrtGaussianCoefficient_nonneg n
  have hfactor : 0 ≤ 2 * (n : ℝ) + 2 := by positivity
  nlinarith [mul_nonneg hfactor hc]
end Auto
