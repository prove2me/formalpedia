-- Prove2me | solution 1 for Auto.thetaTOffcenter_rpow_thirteen_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:39:33.671603+00:00
-- url     : https://prove2.me/submissions/3d26c263-e749-424f-85ce-3c3fae248413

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
theorem _root_.solution :
    Real.rpow (13 / 2 : ℝ) (3 / 2 : ℝ) ≤ 133 / 8 := by
  have hsqrt : Real.sqrt (13 / 2 : ℝ) ≤ 133 / 52 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13 / 2),
      Real.sqrt_nonneg (13 / 2 : ℝ)]
  calc
    Real.rpow (13 / 2 : ℝ) (3 / 2 : ℝ) =
        Real.rpow (13 / 2 : ℝ) (1 / 2 : ℝ) * (13 / 2 : ℝ) := by
      convert Real.rpow_add (by norm_num : (0 : ℝ) < 13 / 2) (1 / 2 : ℝ) 1 using 1 <;> norm_num
    _ = Real.sqrt (13 / 2 : ℝ) * (13 / 2 : ℝ) :=
      congrArg (fun z : ℝ ↦ z * (13 / 2 : ℝ)) (Real.sqrt_eq_rpow (13 / 2 : ℝ)).symm
    _ ≤ (133 / 52 : ℝ) * (13 / 2 : ℝ) := by gcongr
    _ = 133 / 8 := by norm_num
end Auto
