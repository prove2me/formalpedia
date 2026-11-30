-- Prove2me | solution 1 for Auto.aux_smoothing_rescaled_theta_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:22:06.488442+00:00
-- url     : https://prove2.me/submissions/da248da8-588f-49d3-97bb-1c16be3264f0

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_56.hex_62.Thm_Auto_aux_smoothing_rescaled_phi_norm_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (ell : ℤ) (x : ℝ) :
    ‖aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b) x‖ ≤
      ‖((2 : ℝ) ^ ell)⁻¹‖ * SchwartzMap.seminorm ℝ 0 0 b.phi0 +
        ‖((2 : ℝ) ^ (ell + 1))⁻¹‖ * SchwartzMap.seminorm ℝ 0 0 b.phi0 := by
  rw [show windowBasedBumpFunctions.theta b =
      aux_thetaBasic (fun y ↦ b.phi0 y) by rfl,
    aux_realRescaled_thetaBasic]
  exact (norm_sub_le _ _).trans <| add_le_add
    (aux_smoothing_rescaled_phi_norm_le b ((2 : ℝ) ^ ell) x)
    (aux_smoothing_rescaled_phi_norm_le b ((2 : ℝ) ^ (ell + 1)) x)
end Auto
