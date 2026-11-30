-- Prove2me | solution 1 for Auto.aux_constantDerivativeDiagonalSquareRoot_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:11:47.410002+00:00
-- url     : https://prove2.me/submissions/5163aa47-846e-43f4-9797-e0846485c1b9

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_22.hex_40.Thm_Auto_aux_twoBumpEstimate_two_two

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
    C_derivativeDiagonalSquareRoot 2 = 9 * 2 ^ 10 * Real.sqrt 19 := by
  rw [C_derivativeDiagonalSquareRoot, aux_twoBumpEstimate_two_two]
  norm_num [C_gaussianBumpDecay, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hz : 0 ≤ (76 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hmax : (76 : ℝ) ^ (1 / 2 : ℝ) * 12 ≤
      12 * ((76 : ℝ) ^ (1 / 2 : ℝ) * 12) * 16 := by
    nlinarith [mul_nonneg hz (by norm_num : (0 : ℝ) ≤ 12)]
  rw [max_eq_right hmax]
  rw [← Real.sqrt_eq_rpow]
  rw [show (76 : ℝ) = 4 * 19 by norm_num, Real.sqrt_mul (by norm_num)]
  have hsqrt19 : (19 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 19 := by
    rw [← Real.sqrt_eq_rpow]
  rw [hsqrt19]
  norm_num
  ring
end Auto
