-- Prove2me | solution 1 for GlobalTheory.T.mem_maximal_pow_of_jets_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:54.179938+00:00
-- url     : https://prove2.me/submissions/90e3cef7-9dc9-4c15-ad97-ca841461863f

import Mathlib
import Definitions.hex_95.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemMaximalPowOfJetsVanish
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemMaximalPowOfJetsVanishStatement
import Theorems.hex_d3.hex_cc.Thm_GlobalTheory_mem_pow_of_jets_vanish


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
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] (N : ℕ) (Δ : ℕ → A →ₗ[k] k), 2 ≤ N → Δ 0 1 = 1 → (∀ l < N, ∀ u w : A, Δ l (u * w) = ∑ p ∈ Finset.range (l + 1), l.choose p • (Δ p u * Δ (l - p) w)) → (∃ π : A, Δ 1 π = 1) →
 ∃ Q : Ideal A, Q.IsMaximal ∧ (∀ u, u ∈ Q ↔ Δ 0 u = 0) ∧ ∀ f : A, (∀ l < N, Δ l f = 0) → f ∈ Q ^ N := by
  first | exact @GlobalTheory.mem_pow_of_jets_vanish | exact GlobalTheory.mem_pow_of_jets_vanish | (intros; apply GlobalTheory.mem_pow_of_jets_vanish <;> assumption)
end _root_.GlobalTheory.T
