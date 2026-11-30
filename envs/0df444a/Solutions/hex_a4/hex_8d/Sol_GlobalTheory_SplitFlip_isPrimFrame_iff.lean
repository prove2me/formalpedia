-- Prove2me | solution 1 for GlobalTheory.SplitFlip.isPrimFrame_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:42:48.14479+00:00
-- url     : https://prove2.me/submissions/143b6522-e648-4e88-98c7-e54d0ca485d6

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Theorems.hex_2c.hex_c2.Thm_GlobalTheory_SplitFlip_IsUnif_inv_notMem
import Theorems.hex_68.hex_94.Thm_GlobalTheory_SplitFlip_smul_mem_of_int
import Theorems.hex_ec.hex_49.Thm_GlobalTheory_SplitFlip_exists_isUnif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
namespace GlobalTheory.SplitFlip
theorem _root_.solution [Fintype D] {A : Type*} [Fintype A] {Λ : Submodule 𝒪[k] (D → k)} {Y : Matrix A D k} :
    IsPrimFrame Λ Y ↔ Y ∈ matLat A Λ ∧ ∀ c : A → k, c ᵥ* Y ∈ Λ → ∀ i, c i ∈ 𝒪[k] := by
  have hli : Y.rank = Fintype.card A ↔ LinearIndependent k Y.row := by
    rw [rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, eq_comm]; rfl
  have hv : ∀ c : A → k, c ᵥ* Y = ∑ i, c i • Y.row i := fun c => vecMul_eq_sum _ _
  rw [IsPrimFrame, hli]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, fun c hc i => ?_⟩
    have h4 : c ᵥ* Y ∈ Submodule.span 𝒪[k] (Set.range Y.row) := by
      rw [h3]
      exact ⟨(Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, (hv c).symm⟩, hc⟩
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h4
    have := Fintype.linearIndependent_iffₛ.1 h1 (fun i => (c' i : k)) c (by rw [← hv c, ← hc']; rfl) i
    exact this ▸ (c' i).2
  · rintro ⟨h2, h⟩
    obtain ⟨ϖ, hϖ⟩ := exists_isUnif (k := k)
    refine ⟨Fintype.linearIndependent_iff.2 fun c hc i => ?_, h2, le_antisymm ?_ ?_⟩
    · by_contra hi
      have := h (((ϖ : k)⁻¹ * (c i)⁻¹) • c) (by rw [smul_vecMul, hv, hc, smul_zero]; exact Λ.zero_mem) i
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_right₀ hi] at this
      exact hϖ.inv_notMem this
    · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨Submodule.subset_span ⟨i, rfl⟩, h2 i⟩)
    · rintro x ⟨hx, hx'⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hx
      exact Submodule.sum_mem _ fun i _ =>
        smul_mem_of_int (h c (by rw [hv]; exact hx') i) (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.SplitFlip
