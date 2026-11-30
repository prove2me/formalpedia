-- Prove2me | solution 1 for GlobalTheory.T.kummer_automorphism_moves_integers_almost_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:40:40.126772+00:00
-- url     : https://prove2.me/submissions/597c4cb6-f391-45bb-aa01-d838690fd33b

import Mathlib
import Definitions.hex_2b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerAutomorphismMovesIntegersAlmostUnit
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_a6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerAutomorphismMovesIntegersAlmostUnitStatement
import Theorems.hex_87.hex_49.Thm_GlobalTheory_AlmostEt_kummer_moves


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
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ F : Subfield L, ApproxRoot p v F → 0 < v (p : L) → v (p : L) < 1 → ∀ (G : Type) [Group G] [MulSemiringAction G L] (σ : G), (∀ x ∈ F, σ • x = x) → ∀ ζ α : L, IsPrimitiveRoot ζ p → α ≠ 0 → α ^ p ∈ F → σ • α = ζ * α → Moves v ⊤ σ := by
  first | exact @GlobalTheory.AlmostEt.kummer_moves | exact GlobalTheory.AlmostEt.kummer_moves | (intros; apply GlobalTheory.AlmostEt.kummer_moves <;> assumption)
end _root_.GlobalTheory.T
