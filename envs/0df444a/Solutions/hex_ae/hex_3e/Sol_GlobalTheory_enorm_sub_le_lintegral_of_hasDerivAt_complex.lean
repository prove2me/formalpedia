-- Prove2me | solution 1 for GlobalTheory.enorm_sub_le_lintegral_of_hasDerivAt_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:55.752244+00:00
-- url     : https://prove2.me/submissions/6f29e6d9-0dbd-4ec9-871f-c1ea677e153e

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Set Filter Topology
namespace GlobalTheory
theorem _root_.solution (f f' : ℝ → ℂ)
    (h : ∀ s, HasDerivAt f (f' s) s) {a b : ℝ} (hab : a ≤ b) :
    ‖f b - f a‖ₑ ≤ ∫⁻ r in Ioc a b, ‖f' r‖ₑ := by
  have hm : StronglyMeasurable f' := by
    have : f' = deriv f := funext fun s => (h s).deriv.symm
    rw [this]
    exact stronglyMeasurable_deriv f
  by_cases hi : IntegrableOn f' (Ioc a b)
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun s _ => h s)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hi)
    rw [← this, intervalIntegral.integral_of_le hab]
    exact enorm_integral_le_lintegral_enorm _
  · have : ¬ HasFiniteIntegral f' (volume.restrict (Ioc a b)) := fun hf =>
      hi ⟨hm.aestronglyMeasurable, hf⟩
    rw [hasFiniteIntegral_iff_enorm, not_lt] at this
    exact le_top.trans this
end GlobalTheory
