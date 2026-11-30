-- Prove2me | solution 1 for GlobalTheory.T.exists_maximal_mem_pow_of_hasse_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:28:30.354459+00:00
-- url     : https://prove2.me/submissions/185f6470-262e-4683-8808-356d14c772bc

import Mathlib
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseJetVanishingMemPow
import Mathlib
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
import Definitions.hex_ed.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseJetVanishingMemPowStatement
import Theorems.hex_47.hex_93.Thm_GlobalTheory_hasseJet_vanishing_mem_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] (N : ℕ) (Δ : ℕ → A →ₗ[k] k), 2 ≤ N → Δ 0 1 = 1 → (∀ l < N, ∀ u w : A, Δ l (u * w) = ∑ p ∈ Finset.range (l + 1), Δ p u * Δ (l - p) w) → (∃ π : A, Δ 1 π = 1) → ∃ Q : Ideal A, Q.IsMaximal ∧ (∀ u, u ∈ Q ↔ Δ 0 u = 0) ∧ ∀ f : A, (∀ l < N, Δ l f = 0) → f ∈ Q ^ N := by
  first | exact @GlobalTheory.hasseJet_vanishing_mem_pow | exact GlobalTheory.hasseJet_vanishing_mem_pow | (intros; apply GlobalTheory.hasseJet_vanishing_mem_pow <;> assumption)
end _root_.GlobalTheory.T
