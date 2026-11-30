-- Prove2me | solution 1 for IDPDilation.lemma_17_min_average
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:19:42.331649+00:00
-- url     : https://prove2.me/submissions/6ec0658d-f005-499a-a173-e117d1b4f04a

import Mathlib

theorem solution {k k' : ℕ} (hk : 1 ≤ k) (hkk : k ≤ k') (a : ℝ)
    (v : Fin k' → ℝ) (w : Fin k → ℝ) (hmin : ∀ i, a ≤ v i)
    (hsum : ∑ i, v i ≤ ∑ i, w i + ((k' - k : ℕ) : ℝ) * a) :
    a ≤ (1 / (k : ℝ)) * ∑ i, w i ∧ ∃ i, a ≤ w i := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow : (k' : ℝ) * a ≤ ∑ i, v i := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hmin i)
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hcast : ((k' - k : ℕ) : ℝ) = (k' : ℝ) - k := by
    rw [Nat.cast_sub hkk]
  have hka : (k : ℝ) * a ≤ ∑ i, w i := by
    rw [hcast] at hsum
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hkpos]
    linarith
  · by_contra hcon
    push Not at hcon
    have hlt : ∑ i, w i < ∑ _i : Fin k, a := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      · intro i _; exact hcon i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    linarith
