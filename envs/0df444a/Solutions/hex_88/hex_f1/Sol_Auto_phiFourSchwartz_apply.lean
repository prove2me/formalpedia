-- Prove2me | solution 1 for Auto.phiFourSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:04:05.876396+00:00
-- url     : https://prove2.me/submissions/3c6485ea-8a7b-400d-8257-3b6e8b0319c1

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
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ) (x : ℝ) :
    phiFourSchwartz b k x = windowBasedBumpFunctions.phiFour b k x := by
  simp only [phiFourSchwartz, smul_apply, aux_translateSchwartz,
    aux_thetaTildeSchwartz, aux_intervalPrimitiveSchwartz]
  rfl
end Auto
