-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_coefficient_partialSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:25:13.231437+00:00
-- url     : https://prove2.me/submissions/b46ef864-d0b9-45b7-975f-b7ec3e99c06f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_03.hex_4f.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_step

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
    ∑ i ∈ Finset.range n, aux_sqrtGaussianCoefficient i =
      1 - (2 * (n : ℝ) + 2) * aux_sqrtGaussianCoefficient n := by
  let A : ℕ → ℝ := fun i =>
    (2 * (i : ℝ) + 2) * aux_sqrtGaussianCoefficient i
  calc
    ∑ i ∈ Finset.range n, aux_sqrtGaussianCoefficient i =
        ∑ i ∈ Finset.range n, (A i - A (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (aux_derivativeDiagonalSquareRoot_coefficient_step i).symm
    _ = A 0 - A n := Finset.sum_range_sub' A n
    _ = 1 - (2 * (n : ℝ) + 2) * aux_sqrtGaussianCoefficient n := by
      dsimp [A]
      norm_num [aux_sqrtGaussianCoefficient]
end Auto
