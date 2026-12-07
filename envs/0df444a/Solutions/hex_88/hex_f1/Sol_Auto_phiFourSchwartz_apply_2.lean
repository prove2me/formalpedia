-- Prove2me | solution 2 for Auto.phiFourSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:15.759696+00:00
-- url     : https://prove2.me/submissions/fd237f30-f32f-42d8-b921-f17610cc35f5

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
theorem solution (b : windowBasedBumpFunctions) (k : ℤ) (x : ℝ) :
    phiFourSchwartz b k x = windowBasedBumpFunctions.phiFour b k x := by 
  rfl
