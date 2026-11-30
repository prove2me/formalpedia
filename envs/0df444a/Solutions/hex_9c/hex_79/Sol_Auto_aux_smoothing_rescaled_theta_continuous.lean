-- Prove2me | solution 1 for Auto.aux_smoothing_rescaled_theta_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:20:59.839203+00:00
-- url     : https://prove2.me/submissions/9f57fe75-df61-44b6-bae7-f5dec499a09d

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_0d.hex_e7.Thm_Auto_aux_char_realRescaled_continuous

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (ell : ℤ) :
    Continuous (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b)) := by
  rw [show windowBasedBumpFunctions.theta b =
      aux_thetaBasic (fun y ↦ b.phi0 y) by rfl,
    aux_realRescaled_thetaBasic]
  exact (aux_char_realRescaled_continuous _ _ b.phi0.continuous).sub
    (aux_char_realRescaled_continuous _ _ b.phi0.continuous)
end Auto
