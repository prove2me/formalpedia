-- Prove2me | solution 1 for GlobalTheory.SmGL.StagesTwo.mem_parab_lex_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:35:51.922815+00:00
-- url     : https://prove2.me/submissions/fb487a1d-1743-493a-bc7d-50afe9a55b07

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
import Theorems.hex_83.hex_e9.Thm_GlobalTheory_SmGL_StagesTwo_blocks_fst
import Theorems.hex_52.hex_d0.Thm_GlobalTheory_SmGL_StagesTwo_blocks_snd
import Theorems.hex_06.hex_9a.Thm_GlobalTheory_SmGL_mem_parab_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
  {a b n V W U : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
variable (E : (Σ c, m c) ≃ n) (h : a ⊕ b ≃ n) (ψ₀ : (Σ i, m (toLex (Sum.inl i))) ≃ a)
  (ψ₁ : (Σ j, m (toLex (Sum.inr j))) ≃ b)
namespace GlobalTheory.SmGL.StagesTwo
theorem _root_.solution (h0 : ∀ i x, h (.inl (ψ₀ ⟨i, x⟩)) = E ⟨toLex (.inl i), x⟩)
    (h1 : ∀ j x, h (.inr (ψ₁ ⟨j, x⟩)) = E ⟨toLex (.inr j), x⟩) (q : parab k (two h)) :
    (q : GL n k) ∈ parab k E ↔ (blocks k h q).1 ∈ parab k ψ₀ ∧ (blocks k h q).2 ∈ parab k ψ₁ := by
  constructor
  · intro hq
    refine ⟨mem_parab_iff.2 fun i i' x y hlt => ?_, mem_parab_iff.2 fun j j' x y hlt => ?_⟩
    · rw [blocks_fst, h0, h0]
      exact mem_parab_iff.1 hq _ _ x y (Sum.Lex.inl_lt_inl_iff.2 hlt)
    · rw [blocks_snd, h1, h1]
      exact mem_parab_iff.1 hq _ _ x y (Sum.Lex.inr_lt_inr_iff.2 hlt)
  · rintro ⟨hA, hB⟩
    refine mem_parab_iff.2 fun c c' u v hlt => ?_
    obtain ⟨c, rfl⟩ := toLex.surjective c
    obtain ⟨c', rfl⟩ := toLex.surjective c'
    rcases c with i | j <;> rcases c' with i' | j'
    · rw [← h0, ← h0]
      exact mem_parab_iff.1 hA i i' u v (Sum.Lex.inl_lt_inl_iff.1 hlt)
    · exact absurd hlt Sum.Lex.not_inr_lt_inl
    · rw [← h1, ← h0]
      exact (mem_parab_two k).1 q.2 _ _
    · rw [← h1, ← h1]
      exact mem_parab_iff.1 hB j j' u v (Sum.Lex.inr_lt_inr_iff.1 hlt)
end GlobalTheory.SmGL.StagesTwo
