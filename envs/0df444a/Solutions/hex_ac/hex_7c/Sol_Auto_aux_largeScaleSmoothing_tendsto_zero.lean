-- Prove2me | solution 1 for Auto.aux_largeScaleSmoothing_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:03:30.237667+00:00
-- url     : https://prove2.me/submissions/127bac26-d580-4960-8ff1-9f7fdc3dcaa5

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_57.hex_42.Thm_Auto_aux_largeScaleSmoothing_tendsto_integral_norm_atTop
public import Theorems.hex_b1.hex_83.Thm_Auto_aux_eLpNorm_one_le_of_integral_norm_le
public import Theorems.hex_17.hex_a7.Thm_Auto_aux_memW0_convolutionAlong
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (M : RealPlane → ℝ) (hM : MemW0 M)
    (hcancel : ∀ ξ : ℝ, aux_fourierPlane M (ξ, -ξ) = 0) :
    Tendsto (fun t : ℝ => eLpNorm (aux_largeScaleSmoothing M t) 1 volume)
      atTop (nhds 0) := by
  have hraw := aux_largeScaleSmoothing_tendsto_integral_norm_atTop M hM hcancel
  have hraw' : Tendsto (fun t : ℝ => ENNReal.ofReal
      (∫ v : RealPlane, |aux_largeScaleSmoothing M t v|)) atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal hraw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (nhds 0)) hraw'
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hL : Integrable (aux_largeScaleSmoothing M t) := by
      have hconv := aux_memW0_convolutionAlong M hM
        (standardBumpRescale t) (aux_standardBumpRescale_memW0 ht) (1, 1)
      convert aux_memW0_integrable_of_addHaar hconv using 1
      funext v
      apply integral_congr_ae
      filter_upwards [] with q
      have harg : (v.1 - q, v.2 - q) = v - q • (1, 1) := by
        apply Prod.ext <;> dsimp <;> ring
      rw [harg]
    refine aux_eLpNorm_one_le_of_integral_norm_le hL ?_
    simp only [Real.norm_eq_abs]
    exact le_rfl
end Auto
