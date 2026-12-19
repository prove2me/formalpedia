-- Prove2me | solution 1 for AutobidInapprox.msafe_zero_of_matching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:49:38.822773+00:00
-- url     : https://prove2.me/submissions/f813cd44-284a-4299-b062-4ec8f6e738e7

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical
open AutobidInapprox

theorem mzm_general {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (i τ : N) (j : S)
    (hτ : τ ≠ i) (hM : 1 ≤ I.M) (hv : 0 ≤ I.val i j) (hτv : I.M * I.val τ j = I.val i j)
    (hk : ∀ k, k ≠ i → k ≠ τ → I.val k j ≤ I.val i j) :
    (∀ mi, 1 ≤ mi → ¬ I.PacingDominated i mi) ∧ ∀ μ, I.msafe μ i = 0 := by
  have hnd : ∀ mi, 1 ≤ mi → ¬ I.PacingDominated i mi := by
    rintro mi hmi1 ⟨m', hmi, hm'M, h⟩
    have hm1 : 1 ≤ m' := by linarith
    let mo : N → ℝ := fun k => if k = τ then I.M else 1
    have hbd : ∀ i', i' ≠ i → 1 ≤ mo i' ∧ mo i' ≤ I.M := by
      intro i' _
      by_cases h' : i' = τ
      · simp [mo, h', hM]
      · simp [mo, h', hM]
    have hle : I.val i j ≤ m' * I.val i j := by nlinarith
    have hant : ∀ i', i' ≠ i → mo i' * I.val i' j ≤ m' * I.val i j := by
      intro i' hi'
      by_cases h' : i' = τ
      · simp only [mo, h', if_true]; rw [hτv]; exact hle
      · simp only [mo, h', if_false, one_mul]; exact (hk i' hi' h').trans hle
    have := h mo hbd j hant τ hτ
    simp only [mo, if_true] at this
    rw [hτv] at this
    exact lt_irrefl _ this
  refine ⟨hnd, fun μ => ?_⟩
  unfold Instance.msafe
  have : {mi | 1 ≤ mi ∧ I.PacingDominated i mi} = ∅ := by
    ext mi
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact hnd mi
  rw [this, Real.sSup_empty, mul_zero]

theorem solution :
    (∀ {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (i τ : N) (j : S),
      τ ≠ i → 1 ≤ I.M → 0 ≤ I.val i j → I.M * I.val τ j = I.val i j →
      (∀ k, k ≠ i → k ≠ τ → I.val k j ≤ I.val i j) →
      (∀ mi, 1 ≤ mi → ¬ I.PacingDominated i mi) ∧ ∀ μ, I.msafe μ i = 0) ∧
    ∀ (L : Type) [Fintype L], 2 ≤ Fintype.card L → ∀ (η M K : ℝ), 0 ≤ η → 1 ≤ M →
      ∀ (σ : L) (μ : ℝ), (labelGadget L η M K).msafe μ σ = 0 := by
  refine ⟨fun I i τ j hτ hM hv hτv hk => mzm_general I i τ j hτ hM hv hτv hk, ?_⟩
  intro L _ hL η M K hη hM σ μ
  obtain ⟨τ, hτ⟩ := Fintype.exists_ne_of_one_lt_card (by omega) σ
  have hvσ : (labelGadget L η M K).val σ (some σ) = η * M := by simp [labelGadget]
  have hvτ : (labelGadget L η M K).val τ (some σ) = η := by simp [labelGadget, hτ]
  refine (mzm_general (labelGadget L η M K) σ τ (some σ) hτ hM ?_ ?_ ?_).2 μ
  · rw [hvσ]; positivity
  · rw [hvσ, hvτ]; show M * η = η * M; ring
  · intro k hk _
    have : (labelGadget L η M K).val k (some σ) = η := by simp [labelGadget, hk]
    rw [this, hvσ]; nlinarith
