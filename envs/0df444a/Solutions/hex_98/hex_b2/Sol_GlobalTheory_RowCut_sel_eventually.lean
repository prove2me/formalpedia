-- Prove2me | solution 1 for GlobalTheory.RowCut.sel_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:54.801436+00:00
-- url     : https://prove2.me/submissions/40674183-715e-4d6a-a595-0b6f6a4231b5

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
import Theorems.hex_69.hex_d5.Thm_GlobalTheory_RowCut_sel_ne_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Topology Matrix
noncomputable section
open GlobalTheory GlobalTheory.RowCut
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n m : ℕ}
namespace GlobalTheory.RowCut
theorem _root_.solution {X : Matrix (Fin (n + 1)) (Fin (m + 1)) k} (hX : X 0 ≠ 0) :
    ∀ᶠ X' in 𝓝 X, sel X' = sel X := by
  set s := sel X with hs_def
  have hs : X 0 s ≠ 0 := sel_ne_zero hX
  set M := valuation k (X 0 s) with hM_def
  have hM : M ≠ 0 := (Valuation.ne_zero_iff _).2 hs
  have key : ∀ᶠ X' in 𝓝 X, ∀ j, (X 0 j ≠ 0 → valuation k (X' 0 j) = valuation k (X 0 j)) ∧
      (X 0 j = 0 → valuation k (X' 0 j) < M) := by
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous fun X' : Matrix (Fin (n + 1)) (Fin (m + 1)) k => X' 0 j :=
      (continuous_apply j).comp (continuous_apply 0)
    by_cases hj : X 0 j = 0
    · have h0 : {x : k | valuation k x < M} ∈ 𝓝 (X 0 j) := by
        rw [hj]
        exact (IsValuativeTopology.mem_nhds_zero_iff _).2 ⟨Units.mk0 M hM, by simp⟩
      filter_upwards [hc.continuousAt.preimage_mem_nhds h0] with X' h
      exact ⟨fun h' => absurd hj h', fun _ => h⟩
    · have h0 := (valuation k).locally_const ((Valuation.ne_zero_iff _).2 hj)
      filter_upwards [hc.continuousAt.preimage_mem_nhds h0] with X' h
      exact ⟨fun _ => h, fun h' => absurd h' hj⟩
  have htop : ∀ᶠ X' in 𝓝 X, IsTop X' = IsTop X := by
    filter_upwards [key] with X' h
    funext i
    apply propext
    have hvs : valuation k (X' 0 s) = M := (h s).1 hs
    by_cases hi : X 0 i = 0
    · refine iff_of_false (fun h' => ?_) (fun h' => ?_)
      · have := h' s
        rw [hvs] at this
        exact absurd (lt_of_le_of_lt this ((h i).2 hi)) (lt_irrefl _)
      · have := h' s
        rw [hi, map_zero] at this
        exact hM (le_antisymm this zero_le')
    · have hv := (h i).1 hi
      constructor
      · intro h' j
        by_cases hj : X 0 j = 0
        · rw [hj, map_zero]; exact zero_le'
        · rw [← (h j).1 hj, ← hv]; exact h' j
      · intro h' j
        rw [hv]
        by_cases hj : X 0 j = 0
        · exact le_of_lt (lt_of_lt_of_le ((h j).2 hj) (h' s))
        · rw [(h j).1 hj]; exact h' j
  filter_upwards [htop] with X' h
  simp only [sel, h, hs_def]
end GlobalTheory.RowCut
