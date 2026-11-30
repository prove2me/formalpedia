-- Prove2me | solution 1 for GlobalTheory.T.exists_power_series_completion_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:37.283036+00:00
-- url     : https://prove2.me/submissions/5fade97b-4eba-434f-8d0a-03b5a2e55cf2

import Mathlib
import Definitions.hex_06.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbedding
import Definitions.hex_4a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbeddingStatement
import Theorems.hex_53.hex_1e.Thm_GlobalTheory_CurveCompletion_exists_completion_embedding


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
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] (Q : Ideal A), Q.IsMaximal → Q ≠ ⊥ → ∃ (σ : A →ₐ[k] PowerSeries k) (π : A), σ π = PowerSeries.X ∧ Function.Injective σ ∧ (∀ (m : ℕ) (u : A), u ∈ Q ^ m ↔ (PowerSeries.X : PowerSeries k) ^ m ∣ σ u) ∧ ∀ (m : ℕ) (φ : PowerSeries k), ∃ u : A, (PowerSeries.X : PowerSeries k) ^ m ∣ φ - σ u := by
  first | exact @GlobalTheory.CurveCompletion.exists_completion_embedding | exact GlobalTheory.CurveCompletion.exists_completion_embedding | (intros; apply GlobalTheory.CurveCompletion.exists_completion_embedding <;> assumption)
end _root_.GlobalTheory.T
