-- Prove2me | solution 1 for Auto.aux_smoothing_G_high_scale_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:57:05.388411+00:00
-- url     : https://prove2.me/submissions/b17e08eb-27cb-490f-8db4-004988c3eb98

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_d8.hex_c0.Thm_Auto_aux_smoothing_G_integrable
public import Theorems.hex_1c.hex_f4.Thm_Auto_aux_smoothing_scaled_convolution_tendsto_L2_succ

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Tendsto (fun N : ℕ => eLpNorm
      (aux_realConvolution (aux_smoothing_G b)
        (aux_realRescaled ((2 : ℝ) ^ ((N + 1 : ℕ) : ℤ))
          (fun y ↦ b.phi0 y))) 2 volume) atTop (nhds 0) := by
  refine aux_smoothing_scaled_convolution_tendsto_L2_succ _ _
    (aux_smoothing_G_integrable b) b.phi0.integrable b.phi0.continuous.measurable
    (SchwartzMap.seminorm ℝ 0 0 b.phi0) ?_
  intro y
  simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ b.phi0 y
end Auto
