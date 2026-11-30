-- Prove2me | solution 1 for logHolo_eq_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:03:07.730834+00:00
-- url     : https://prove2.me/submissions/bc4cc959-be38-4204-a844-e2b76e43dea0

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_31.hex_da.Thm_norm_mul_le_of_mem_ball
public import Theorems.hex_9a.hex_75.Thm_one_sub_le_norm_one_add
public import Theorems.hex_ec.hex_89.Thm_norm_log_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}
theorem _root_.solution (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w : ℂ} (hw : w ∈ ball c r) :
    logHolo G a c w = (logHoloC G a c w).re := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hm : 0 < 1 - r * A := by linarith
  have hint : Integrable (fun η => (G η : ℂ) * Complex.log (1 + (w - c) * a η)) := by
    refine Integrable.mono' (hG.norm.mul_const (|Real.log (1 - r * A)| + 1 + π)) ?_
      (Eventually.of_forall fun η => ?_)
    · exact (Complex.measurable_ofReal.comp_aemeasurable hG.aemeasurable).aestronglyMeasurable.mul
        ((Complex.measurable_log.comp (measurable_const.add
          (measurable_const.mul ha))).aestronglyMeasurable)
    · have h1 := norm_mul_le_of_mem_ball hA hw η
      rw [norm_mul, Complex.norm_real]
      refine mul_le_mul_of_nonneg_left (norm_log_le hm ?_ ?_) (norm_nonneg _)
      · exact le_trans (by linarith) one_sub_le_norm_one_add
      · calc ‖1 + (w - c) * a η‖ ≤ ‖(1 : ℂ)‖ + ‖(w - c) * a η‖ := norm_add_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
  unfold logHolo logHoloC
  have h := integral_re hint
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  congr 1
  funext η
  simp [Complex.log_re]
