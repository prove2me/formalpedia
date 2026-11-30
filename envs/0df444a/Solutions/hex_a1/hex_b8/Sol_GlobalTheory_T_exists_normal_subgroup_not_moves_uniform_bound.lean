-- Prove2me | solution 1 for GlobalTheory.T.exists_normal_subgroup_not_moves_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:42:26.310128+00:00
-- url     : https://prove2.me/submissions/d26771b5-29d1-443c-b342-92a257365ace

import Mathlib
import Definitions.hex_71.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBound
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBoundStatement
import Theorems.hex_8b.hex_9e.Thm_GlobalTheory_AlmostEt_exists_normal_not_moves_uniform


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
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L] [Finite G], (∀ (g : G) (x : L), v (g • x) = v x) → ∃ N : Subgroup G, N.Normal ∧ (∀ σ : G, σ ∈ N ↔ ¬ Moves v ⊤ σ) ∧ ∃ i : ℝ≥0, i < 1 ∧ ∀ τ ∈ N, ∀ x : L, v x ≤ 1 → v (τ • x - x) ≤ i := by
  first | exact @GlobalTheory.AlmostEt.exists_normal_not_moves_uniform | exact GlobalTheory.AlmostEt.exists_normal_not_moves_uniform | (intros; apply GlobalTheory.AlmostEt.exists_normal_not_moves_uniform <;> assumption)
end _root_.GlobalTheory.T
