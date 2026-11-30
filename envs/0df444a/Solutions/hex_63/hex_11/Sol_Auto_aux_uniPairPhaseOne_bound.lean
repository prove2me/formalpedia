-- Prove2me | solution 1 for Auto.aux_uniPairPhaseOne_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:13.318762+00:00
-- url     : https://prove2.me/submissions/6e10325d-36f0-4b97-8e30-18bcd852c295

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_2b.hex_f6.Thm_Auto_aux_uniPairProfile_deriv_bound
public import Theorems.hex_6b.hex_f5.Thm_Auto_aux_uniPair_halfPi_abs_le_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) : |aux_uniPairPhaseOne x| ≤ 16 := by
  have hprofile := aux_uniPairProfile_deriv_bound 1 (by norm_num) (by norm_num) x
  norm_num at hprofile
  have hprofile' : |iteratedDeriv 1 aux_uniPairProfile x| ≤ 8 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hprofile
  rw [aux_uniPairPhaseOne, abs_mul, abs_neg]
  calc
    |Real.pi / 2| * |iteratedDeriv 1 aux_uniPairProfile x| ≤ 2 * 8 :=
      mul_le_mul aux_uniPair_halfPi_abs_le_two hprofile' (abs_nonneg _) (by norm_num)
    _ = 16 := by norm_num
end Auto
