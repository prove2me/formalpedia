-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_derivTerm_le_bracket
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:24.060523+00:00
-- url     : https://prove2.me/submissions/bcd2afb6-aff0-40b6-8b5a-5b7e45f6d479

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_70.hex_4e.Thm_Auto_aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bracket
public import Theorems.hex_e7.hex_fe.Thm_Auto_aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le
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
theorem _root_.solution (x : ℝ) (n : ℕ) :
    |aux_sqrtGaussianCoefficient n *
        deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x| ≤
      C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 *
        aux_sqrtGaussianCoefficient n := by
  rw [abs_mul, abs_of_nonneg (aux_sqrtGaussianCoefficient_nonneg n)]
  have h := aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bracket
    (x := x) (aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le n)
  calc
    aux_sqrtGaussianCoefficient n *
        |deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x| ≤
        aux_sqrtGaussianCoefficient n *
          (C_gaussianBumpDecay 1 2 * bracketBump x ^ 2) :=
      mul_le_mul_of_nonneg_left h (aux_sqrtGaussianCoefficient_nonneg n)
    _ = C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 *
        aux_sqrtGaussianCoefficient n := by ring
end Auto
