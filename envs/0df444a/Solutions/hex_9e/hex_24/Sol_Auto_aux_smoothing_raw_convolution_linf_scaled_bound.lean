-- Prove2me | solution 1 for Auto.aux_smoothing_raw_convolution_linf_scaled_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:32:59.447506+00:00
-- url     : https://prove2.me/submissions/bfce524e-de42-475d-90b4-7abb01875e45

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_11.hex_f4.Thm_Auto_aux_smoothing_realRescaled_abs_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f psi : ℝ → ℝ)
    (hf : Integrable f) (hpsim : Measurable psi) (C t x : ℝ)
    (hC : ∀ y, |psi y| ≤ C) (ht : 0 < t) :
    ‖aux_realConvolution f (aux_realRescaled t psi) x‖ ≤
      (C * t⁻¹) * ∫ y : ℝ, ‖f y‖ := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ => aux_realRescaled t psi (x - y)) := by
    unfold aux_realRescaled
    exact (measurable_const.mul
      (hpsim.comp (measurable_const.mul (measurable_const.sub measurable_id)))).aestronglyMeasurable
  have hbound : ∀ᵐ y : ℝ, ‖aux_realRescaled t psi (x - y)‖ ≤ C * t⁻¹ := by
    filter_upwards [] with y
    exact aux_smoothing_realRescaled_abs_bound psi C t (x - y) hC ht
  have hint : Integrable (fun y : ℝ => f y * aux_realRescaled t psi (x - y)) := by
    convert hf.bdd_mul hmeas hbound using 1
    funext y
    ring
  have hmajor : Integrable (fun y : ℝ => ‖f y‖ * (C * t⁻¹)) :=
    hf.norm.mul_const _
  calc
    ‖aux_realConvolution f (aux_realRescaled t psi) x‖ ≤
        ∫ y : ℝ, ‖f y * aux_realRescaled t psi (x - y)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, ‖f y‖ * (C * t⁻¹) := by
      apply integral_mono hint.norm hmajor
      intro y
      change ‖f y * aux_realRescaled t psi (x - y)‖ ≤ ‖f y‖ * (C * t⁻¹)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (aux_smoothing_realRescaled_abs_bound psi C t (x - y) hC ht) (norm_nonneg _)
    _ = (C * t⁻¹) * ∫ y : ℝ, ‖f y‖ := by
      rw [integral_mul_const]
      ring
end Auto
