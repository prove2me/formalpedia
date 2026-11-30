-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_derivTerms_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:22.998936+00:00
-- url     : https://prove2.me/submissions/613af3cd-1c90-485a-b2e7-eb2f15a2a69b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_0a.hex_44.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_summable
public import Theorems.hex_99.hex_26.Thm_Auto_aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_uniform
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
theorem _root_.solution (x : ℝ) : Summable
    (fun n : ℕ => aux_sqrtGaussianCoefficient n *
      deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x) := by
  let c : ℝ := C_gaussianBumpDecay 1 2
  refine (aux_derivativeDiagonalSquareRoot_coefficient_summable.mul_left c).of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (aux_sqrtGaussianCoefficient_nonneg n)]
  have h := aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_uniform
    (x := x) (aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le n)
  calc
    aux_sqrtGaussianCoefficient n *
        |deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x| ≤
        aux_sqrtGaussianCoefficient n * c :=
      mul_le_mul_of_nonneg_left (by simpa only [c] using h)
        (aux_sqrtGaussianCoefficient_nonneg n)
    _ = c * aux_sqrtGaussianCoefficient n := by ring
end Auto
