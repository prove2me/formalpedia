-- Prove2me | solution 1 for RandMatDisc.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:58.515259+00:00
-- url     : https://prove2.me/submissions/54089656-18e7-4ea4-8abd-d0c9e26bcdb4

import Definitions.hex_3c.hex_2f.Def_RandMatDisc_capCount

open RandMatDisc

theorem solution {D N : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin D)) (ξ : Fin N → ℝ) (t p : ℝ)
    (hξ : ∀ i, ξ i = 1 ∨ ξ i = -1)
    (hcap : ∀ u : EuclideanSpace ℝ (Fin D), ‖u‖ = 1 →
      p * N / 2 ≤ (capCount u (fun i => ξ i • g i) t : ℝ)) :
    ∀ σ : Fin N → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → (hammingDist σ ξ : ℝ) ≤ p / 8 * N →
      ∀ u : EuclideanSpace ℝ (Fin D), ‖u‖ = 1 →
        3 * p * N / 8 ≤ (capCount u (fun i => σ i • g i) t : ℝ) := by
  intro σ _ hdist u hu
  have hcount : capCount u (fun i => ξ i • g i) t ≤
      capCount u (fun i => σ i • g i) t + hammingDist σ ξ := by
    unfold capCount hammingDist
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases heq : σ i = ξ i
    · exact Or.inl (by rw [heq]; exact hi)
    · exact Or.inr heq
  have hreal := Nat.cast_le (α := ℝ) |>.mpr hcount
  rw [Nat.cast_add] at hreal
  linarith only [hcap u hu, hreal, hdist]
