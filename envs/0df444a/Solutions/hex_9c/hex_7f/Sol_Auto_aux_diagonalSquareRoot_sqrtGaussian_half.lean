-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_sqrtGaussian_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:20:21.228556+00:00
-- url     : https://prove2.me/submissions/f5b77d0e-b6fd-4057-a970-e7b324f3b94a

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (z : ℝ) :
    Real.sqrt (Auto.gaussian z) =
      Auto.gaussian (z * (Real.sqrt 2)⁻¹) := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (aux_gaussian_pos _).le).mp
  rw [Real.sq_sqrt (aux_gaussian_pos _).le]
  unfold Auto.gaussian
  rw [← Real.exp_nat_mul]
  congr 1
  have hsqrt : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hsqrt]
  ring
end Auto
