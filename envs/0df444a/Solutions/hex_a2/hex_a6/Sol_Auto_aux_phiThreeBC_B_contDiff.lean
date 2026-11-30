-- Prove2me | solution 1 for Auto.aux_phiThreeBC.B_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:09:56.249959+00:00
-- url     : https://prove2.me/submissions/68eb98b4-a0ce-4ce7-b806-50ecfc07ddb4

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_3b.hex_d8.Thm_Auto_aux_phiThreeBC_F_contDiff

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeBC
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ) :
    ContDiff ℝ 3 (B b k) := by
  exact (F_contDiff b).comp (contDiff_const.mul contDiff_id)
end Auto.aux_phiThreeBC
