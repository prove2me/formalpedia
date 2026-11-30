-- Prove2me | solution 1 for GlobalTheory.Harm.cross_rowForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:30:49.878893+00:00
-- url     : https://prove2.me/submissions/93793140-237c-46b5-be94-3930bf511616

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution [DecidableEq T] (t t₁ t₂ : T) (a : Fin p) (b : Fin q)
    (r₁ r₂ : Fin p ⊕ Fin q) (v w : κ → R) :
    cross t a b (rowForm t₁ r₁ v) (rowForm t₂ r₂ w : Poly R T p q κ) =
      if (t₁ = t ∧ r₁ = Sum.inl a) ∧ t₂ = t ∧ r₂ = Sum.inr b then C (v ⬝ᵥ w) else 0 := by
  simp only [cross, pderiv_rowForm]
  by_cases h₁ : t₁ = t ∧ r₁ = Sum.inl a <;> by_cases h₂ : t₂ = t ∧ r₂ = Sum.inr b <;>
    simp [h₁, h₂, dotProduct]
end GlobalTheory.Harm
