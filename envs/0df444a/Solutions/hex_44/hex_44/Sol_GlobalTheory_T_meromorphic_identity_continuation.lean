-- Prove2me | solution 1 for GlobalTheory.T.meromorphic_identity_continuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:38:21.575347+00:00
-- url     : https://prove2.me/submissions/30fbf924-8dea-4cb3-8703-96ba61e42ff1

import Mathlib
import Definitions.hex_47.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicIdentityContinuation
import Mathlib
import Definitions.hex_75.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicIdentityContinuationStatement
import Theorems.hex_39.hex_62.Thm_GlobalTheory_identity_of_localForm_halfPlane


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
theorem _root_.solution : ∀ (f₁ f₂ : ℂ → ℂ) (c : ℝ),
    (∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → ℂ), U ∈ 𝓝 s₀ ∧ (∀ s ∈ U, s ≠ s₀ → Hol s = (s - s₀) ^ k * f₁ s) ∧
      DifferentiableOn ℂ Hol U) →
    (∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → ℂ), U ∈ 𝓝 s₀ ∧ (∀ s ∈ U, s ≠ s₀ → Hol s = (s - s₀) ^ k * f₂ s) ∧
      DifferentiableOn ℂ Hol U) →
    (∀ s : ℂ, c < s.re → f₁ s = f₂ s) → ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, f₁ s = f₂ s := by
  first | exact @GlobalTheory.identity_of_localForm_halfPlane | exact GlobalTheory.identity_of_localForm_halfPlane | (intros; apply GlobalTheory.identity_of_localForm_halfPlane <;> assumption)
end _root_.GlobalTheory.T
