-- Prove2me | solution 1 for GlobalTheory.T.movesIntegersAlmostUnit_of_coprime_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:20:22.610216+00:00
-- url     : https://prove2.me/submissions/921f8f8e-1f05-4ba7-859e-cd5d43954506

import Mathlib
import Definitions.hex_1c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MovesIntegersAlmostUnitOfCoprimeOrder
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_20.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MovesIntegersAlmostUnitOfCoprimeOrderStatement
import Theorems.hex_b3.hex_de.Thm_GlobalTheory_AlmostEt_moves_top_of_coprime_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ F : Subfield L, ApproxRoot p v F → 0 < v (p : L) → v (p : L) < 1 → ∀ (G : Type) [Group G] [MulSemiringAction G L], (∀ (g : G) (x : L), v (g • x) = v x) → ∀ σ : G, (∀ x ∈ F, σ • x = x) → ∀ l : ℕ, Nat.Coprime l p → σ ^ l = 1 → (∃ y : L, σ • y ≠ y) → Moves v ⊤ σ := by
  first | exact @GlobalTheory.AlmostEt.moves_top_of_coprime_order | exact GlobalTheory.AlmostEt.moves_top_of_coprime_order | (intros; apply GlobalTheory.AlmostEt.moves_top_of_coprime_order <;> assumption)
end _root_.GlobalTheory.T
