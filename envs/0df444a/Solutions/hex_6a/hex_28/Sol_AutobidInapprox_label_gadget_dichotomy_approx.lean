-- Prove2me | solution 1 for AutobidInapprox.label_gadget_dichotomy_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:59:43.261491+00:00
-- url     : https://prove2.me/submissions/91a59873-391f-4c4f-99e7-3083228c2f89

import Mathlib
import Theorems.hex_c6.hex_1d.Thm_AutobidInapprox_lemma_3_6_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {L : Type} [Fintype L] (η M K β ε' : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1) (hL : 2 ≤ Fintype.card L)
    (hK1 : M * Fintype.card L + K ≤ (1 - β) ^ 2 * (Fintype.card L + K) * (1 + ε'))
    (hK2 : M * Fintype.card L + K ≤ (1 - β) * K * (1 + ε'))
    (m : L → ℝ) (x : L → Option L → ℝ)
    (h : (labelGadget L η M K).IsApproxEquilibrium β m x) :
    (∀ σ, m σ ≤ 1 + ε' ∨ (1 - β) * M ≤ m σ) ∧
      (1 + ε' < (1 - β) * M → ∀ σ σ', σ ≠ σ' → (1 - β) * M ≤ m σ → m σ' ≤ 1 + ε') := by
  have h1β : 0 < 1 - β := by linarith
  have hLpos : (0 : ℝ) < Fintype.card L := by
    have : (2 : ℝ) ≤ Fintype.card L := by exact_mod_cast hL
    linarith
  have pair : ∀ σ σ' : L, σ ≠ σ' → min (m σ) (m σ') ≤ secondHighest m := by
    intro σ σ' hne
    unfold secondHighest
    exact (Finset.le_fold_max _).2
      (Or.inr ⟨(σ, σ'), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, le_rfl⟩)
  rcases (lemma_3_6_approx η M K β hη hM hK hβ0 hβ hL).2 m x h with h1 | ⟨⟨σ₀, hσ₀⟩, h2⟩
  · have small : ∀ σ, m σ ≤ 1 + ε' := by
      intro σ
      have hc : 0 < (1 - β) ^ 2 * (Fintype.card L + K) := by positivity
      have := le_trans (h1 σ) hK1
      exact le_of_mul_le_mul_left (by linarith) hc
    exact ⟨fun σ => Or.inl (small σ), fun _ _ σ' _ _ => small σ'⟩
  · have hc : 0 < (1 - β) * K := by positivity
    have hsec : secondHighest m ≤ 1 + ε' :=
      le_of_mul_le_mul_left (by linarith [le_trans h2 hK2]) hc
    refine ⟨fun σ => ?_, fun hgap σ σ' hne hσ => ?_⟩
    · by_cases hσ : (1 - β) * M ≤ m σ
      · exact Or.inr hσ
      · push Not at hσ
        have hne : σ ≠ σ₀ := by rintro rfl; linarith
        have := pair σ σ₀ hne
        rw [min_eq_left (by linarith)] at this
        exact Or.inl (le_trans this hsec)
    · have := le_trans (pair σ σ' hne) hsec
      rcases min_le_iff.1 this with k | k
      · linarith
      · exact k
