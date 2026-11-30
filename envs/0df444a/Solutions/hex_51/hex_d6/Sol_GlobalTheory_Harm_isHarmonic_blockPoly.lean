-- Prove2me | solution 1 for GlobalTheory.Harm.isHarmonic_blockPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:41.540003+00:00
-- url     : https://prove2.me/submissions/c0138dc2-1cc2-4b35-8b2a-7ea3fc2eeb87

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Theorems.hex_e1.hex_00.Thm_GlobalTheory_Harm_det_mem_of_forall_mem
import Theorems.hex_9a.hex_61.Thm_GlobalTheory_Harm_isHarmonic_of_mem_supported

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype κ] [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (col : T → (i : Fin p) → Fin (i.val + 1) → κ) (col' : T → (i : Fin q) → Fin (i.val + 1) → κ)
    (h : ∀ t i j a b, c t i ≠ 0 → c' t j ≠ 0 → col t i a ≠ col' t j b) :
    IsHarmonic (blockPoly R c c' col col') := by
  refine isHarmonic_of_mem_supported
    (s := {v | ∃ t r i a, c t i ≠ 0 ∧ v = xVar t r (col t i a)} ∪
      {v | ∃ t r i a, c' t i ≠ 0 ∧ v = yVar t r (col' t i a)}) ?_ ?_
  · rintro t a b k (⟨t₁, r₁, i₁, a₁, h₁, e₁⟩ | ⟨t₁, r₁, i₁, a₁, h₁, e₁⟩)
      (⟨t₂, r₂, i₂, a₂, h₂, e₂⟩ | ⟨t₂, r₂, i₂, a₂, h₂, e₂⟩) <;>
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at e₁ e₂
    obtain ⟨rfl, -, e₁⟩ := e₁
    obtain ⟨rfl, -, e₂⟩ := e₂
    exact h _ _ _ _ _ h₁ h₂ (e₁.symm.trans e₂)
  · refine prod_mem fun t _ => mul_mem (prod_mem fun i _ => ?_) (prod_mem fun i _ => ?_)
    · by_cases hc : c t i = 0
      · rw [hc, pow_zero]; exact one_mem _
      · refine pow_mem (det_mem_of_forall_mem _ _ fun a b => ?_) _
        exact Algebra.subset_adjoin (Set.mem_image_of_mem X (Or.inl ⟨_, _, _, _, hc, rfl⟩))
    · by_cases hc : c' t i = 0
      · rw [hc, pow_zero]; exact one_mem _
      · refine pow_mem (det_mem_of_forall_mem _ _ fun a b => ?_) _
        exact Algebra.subset_adjoin (Set.mem_image_of_mem X (Or.inr ⟨_, _, _, _, hc, rfl⟩))
end GlobalTheory.Harm
