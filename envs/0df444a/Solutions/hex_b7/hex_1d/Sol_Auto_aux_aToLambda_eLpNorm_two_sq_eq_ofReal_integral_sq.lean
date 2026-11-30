-- Prove2me | solution 1 for Auto.aux_aToLambda.eLpNorm_two_sq_eq_ofReal_integral_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:15:15.201697+00:00
-- url     : https://prove2.me/submissions/6097d7ef-c3ac-468d-b7bd-8f3e8f588a10

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (hg : Integrable (fun x => g x ^ 2) μ) :
    eLpNorm g 2 μ ^ 2 = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
  rw [show eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := g)
      (p := (2 : NNReal)) (by norm_num : (2 : NNReal) ≠ 0)
    simpa [ENNReal.rpow_two] using h]
  rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun x => sq_nonneg (g x))]
  apply lintegral_congr_ae
  filter_upwards [] with x
  calc
    ‖g x‖ₑ ^ (2 : ℝ) = (ENNReal.ofReal |g x|) ^ (2 : ℝ) := by
      rw [Real.enorm_eq_ofReal_abs]
    _ = ENNReal.ofReal (|g x| ^ (2 : ℝ)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
    _ = ENNReal.ofReal (g x ^ 2) := by
      congr 1
      rw [Real.rpow_two, sq_abs]
end Auto.aux_aToLambda
