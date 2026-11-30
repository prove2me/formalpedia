-- Prove2me | solution 1 for GlobalTheory.AlmostEt.exists_normal_not_moves_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:31:39.606986+00:00
-- url     : https://prove2.me/submissions/a9c0cb43-9e4c-4803-b999-0d4124bdcd77

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_71.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBound
import Theorems.hex_ad.hex_db.Thm_GlobalTheory_AlmostEt_smallSubgroup_normal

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
open GlobalTheory GlobalTheory.AlmostEt
variable {L : Type} [Field L] {G : Type} [Group G] [MulSemiringAction G L]
namespace GlobalTheory.AlmostEt
theorem _root_.solution :
    ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L]
      [Finite G], (∀ (g : G) (x : L), v (g • x) = v x) →
      ∃ N : Subgroup G, N.Normal ∧ (∀ σ : G, σ ∈ N ↔ ¬ Moves v ⊤ σ) ∧
        ∃ i : ℝ≥0, i < 1 ∧ ∀ τ ∈ N, ∀ x : L, v x ≤ 1 → v (τ • x - x) ≤ i := by
  intro L _ v G _ _ _ hv
  refine ⟨smallSubgroup v hv, smallSubgroup_normal v hv, fun σ => Iff.rfl, ?_⟩
  have hc : ∀ τ : G, ∃ r : ℝ≥0, r < 1 ∧
      (¬ Moves v ⊤ τ → ∀ x : L, v x ≤ 1 → v (τ • x - x) ≤ r) := by
    intro τ
    by_cases h : Moves v ⊤ τ
    · exact ⟨0, zero_lt_one, fun h' => absurd h h'⟩
    · obtain ⟨r, hr, h1⟩ := (not_moves_top_iff v τ).1 h
      exact ⟨r, hr, fun _ => h1⟩
  choose f hf1 hf2 using hc
  letI := Fintype.ofFinite G
  refine ⟨Finset.univ.sup f, ?_, ?_⟩
  · rw [Finset.sup_lt_iff zero_lt_one]
    exact fun τ _ => hf1 τ
  · intro τ hτ x hx
    exact (hf2 τ hτ x hx).trans (Finset.le_sup (f := f) (Finset.mem_univ τ))
end GlobalTheory.AlmostEt
