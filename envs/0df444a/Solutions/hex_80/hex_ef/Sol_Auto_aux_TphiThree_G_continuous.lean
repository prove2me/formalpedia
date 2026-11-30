-- Prove2me | solution 1 for Auto.aux_TphiThree_G_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:13.627278+00:00
-- url     : https://prove2.me/submissions/0fca40b9-b2f1-445e-b8af-0767dda1677a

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
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Continuous (aux_TphiThree_G b) := by
  have hKBound : BddAbove (Set.range fun x ↦ ‖b.phi0 x‖) := by
    refine ⟨SchwartzMap.seminorm ℝ 0 0 b.phi0, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ b.phi0 x
  change Continuous (fun x ↦
    aux_realConvolution (aux_indicator (Set.Ico (0 : ℝ) 1))
      (fun y ↦ b.phi0 y) x - b.phi0 x)
  exact (BddAbove.continuous_convolution_right_of_integrable
    (ContinuousLinearMap.mul ℝ ℝ) hKBound aux_TphiThree_indicator_Ico_integrable
      b.phi0.continuous).sub b.phi0.continuous
end Auto
