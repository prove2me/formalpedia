-- Prove2me | solution 1 for GlobalTheory.ConeSch.hasFDerivAt_integral_curry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:49:05.652934+00:00
-- url     : https://prove2.me/submissions/4772a41c-6566-450e-b115-4011bc7e7064

import Mathlib
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzIteratedIntegral
import Theorems.hex_51.hex_f3.Thm_GlobalTheory_ConeSch_integral_curryLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ConeSch
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.ConeSch
theorem _root_.solution {α : Type} [MeasurableSpace α] (ν : Measure α) {n : ℕ}
    (F : α → V → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ)
    (F' : α → V → ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℂ) (c : α → ℝ)
    (hF : ∀ a v, HasFDerivAt (F a) (F' a v).curryLeft v)
    (hFm : ∀ v, AEStronglyMeasurable (fun a => F a v) ν) (hFi : ∀ v, Integrable (fun a => F a v) ν)
    (hF'm : ∀ v, AEStronglyMeasurable (fun a => F' a v) ν) (hb : ∀ a v, ‖F' a v‖ ≤ c a)
    (hc : Integrable c ν) (v : V) :
    HasFDerivAt (fun w => ∫ a, F a w ∂ν) (∫ a, F' a v ∂ν).curryLeft v := by
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν) (F := fun w a => F a w)
    (F' := fun w a => (F' a w).curryLeft) (x₀ := v) (bound := c) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun w => hFm w) (hFi v)
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ).continuous.comp_aestronglyMeasurable (hF'm v))
    (ae_of_all _ fun a w _ => by simpa using hb a w) hc (ae_of_all _ fun a w _ => hF a w)
  rw [integral_curryLeft] at h
  exact h
end GlobalTheory.ConeSch
