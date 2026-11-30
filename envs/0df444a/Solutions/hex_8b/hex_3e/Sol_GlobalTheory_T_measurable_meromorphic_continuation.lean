-- Prove2me | solution 1 for GlobalTheory.T.measurable_meromorphic_continuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:37:07.930391+00:00
-- url     : https://prove2.me/submissions/afb22d46-e4b3-4b6c-a07c-908fc93861ea

import Mathlib
import Definitions.hex_10.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableMeromorphicContinuation
import Mathlib
import Definitions.hex_09.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableMeromorphicContinuationStatement
import Theorems.hex_a9.hex_1b.Thm_GlobalTheory_measurable_eventually_of_meromorphic_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Type} [MeasurableSpace X] (Eis : ℂ → X → ℂ) (c : ℝ),
    (∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → X → ℂ), U ∈ 𝓝 s₀ ∧
      (∀ s ∈ U, s ≠ s₀ → ∀ g, Hol s g = (s - s₀) ^ k * Eis s g) ∧ ∀ g, DifferentiableOn ℂ (Hol · g) U) →
    (∀ s : ℂ, c < s.re → Measurable (Eis s)) → ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, Measurable (Eis s) := by
  first | exact @GlobalTheory.measurable_eventually_of_meromorphic_family | exact GlobalTheory.measurable_eventually_of_meromorphic_family | (intros; apply GlobalTheory.measurable_eventually_of_meromorphic_family <;> assumption)
end _root_.GlobalTheory.T
