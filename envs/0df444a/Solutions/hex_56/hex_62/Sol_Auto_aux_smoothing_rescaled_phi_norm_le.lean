-- Prove2me | solution 1 for Auto.aux_smoothing_rescaled_phi_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:01:08.781939+00:00
-- url     : https://prove2.me/submissions/864d689d-1536-4bcc-860f-027de9759556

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
theorem _root_.solution
    (b : windowBasedBumpFunctions) (t x : ℝ) :
    ‖aux_realRescaled t (fun y ↦ b.phi0 y) x‖ ≤
      ‖t⁻¹‖ * SchwartzMap.seminorm ℝ 0 0 b.phi0 := by
  unfold aux_realRescaled
  rw [norm_mul]
  gcongr
  simpa [Real.norm_eq_abs] using
    SchwartzMap.norm_le_seminorm ℝ b.phi0 (t⁻¹ * x)
end Auto
