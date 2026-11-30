-- Prove2me | solution 1 for Auto.thetaTOffcenter_rpow_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:38:11.782544+00:00
-- url     : https://prove2.me/submissions/c8a07f2f-74b2-4d9f-bc0f-d756499b9401

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution : Real.rpow 3 (3 / 2 : ℝ) ≤ 6 := by
  have hsqrt : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  calc
    Real.rpow 3 (3 / 2 : ℝ) = Real.rpow 3 (1 / 2 : ℝ) * 3 := by
      convert Real.rpow_add (by norm_num : (0 : ℝ) < 3) (1 / 2 : ℝ) 1 using 1 <;> norm_num
    _ = Real.sqrt 3 * 3 := congrArg (fun z : ℝ ↦ z * 3) (Real.sqrt_eq_rpow 3).symm
    _ ≤ 2 * 3 := by gcongr
    _ = 6 := by norm_num
end Auto
