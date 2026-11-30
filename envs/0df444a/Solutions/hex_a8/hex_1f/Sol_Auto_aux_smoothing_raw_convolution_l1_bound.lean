-- Prove2me | solution 1 for Auto.aux_smoothing_raw_convolution_l1_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:23:40.693127+00:00
-- url     : https://prove2.me/submissions/3b43cc5f-6cce-4ea9-9059-cb5b0aa8a260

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
theorem _root_.solution (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x : ℝ, ‖aux_realConvolution f g x‖) ≤
      (∫ x : ℝ, ‖f x‖) * (∫ x : ℝ, ‖g x‖) := by
  have hconv : Integrable (aux_realConvolution f g) :=
    hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg
  have hD : Integrable (fun z : ℝ × ℝ => f z.2 * g (z.1 - z.2))
      ((volume : Measure ℝ).prod volume) :=
    hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg
  have hright : Integrable (fun x : ℝ => ∫ y : ℝ, ‖f y * g (x - y)‖) := by
    simpa only [Measure.volume_eq_prod] using hD.integral_norm_prod_left
  calc
    (∫ x : ℝ, ‖aux_realConvolution f g x‖) ≤
        ∫ x : ℝ, ∫ y : ℝ, ‖f y * g (x - y)‖ := by
      apply integral_mono hconv.norm hright
      intro x
      exact norm_integral_le_integral_norm _
    _ = ∫ y : ℝ, ∫ x : ℝ, ‖f y * g (x - y)‖ := by
      simpa only [Measure.volume_eq_prod] using (integral_integral_swap hD.norm)
    _ = ∫ y : ℝ, ‖f y‖ * (∫ x : ℝ, ‖g x‖) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [show (fun x : ℝ => ‖f y * g (x - y)‖) =
          fun x => ‖f y‖ * ‖g (x - y)‖ by
            funext x
            rw [norm_mul], integral_const_mul,
          integral_sub_right_eq_self (fun x : ℝ => ‖g x‖) y]
    _ = (∫ y : ℝ, ‖f y‖) * (∫ x : ℝ, ‖g x‖) := by
      rw [integral_mul_const]
end Auto
