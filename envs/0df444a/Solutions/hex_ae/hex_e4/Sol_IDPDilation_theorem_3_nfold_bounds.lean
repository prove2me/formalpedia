-- Prove2me | solution 1 for IDPDilation.theorem_3_nfold_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:40:55.50984+00:00
-- url     : https://prove2.me/submissions/88dd99ea-2fe3-4904-8520-1a0fff74f163

import Mathlib

theorem solution {n s t : ℕ} (Δ : ℕ) (D : Fin n → Matrix (Fin s) (Fin t) ℤ)
    (hD : ∀ i a b, |D i a b| ≤ Δ) (l u : Fin n → Fin t → ℤ) (R : ℤ)
    (hR : ∀ i k, u i k - l i k ≤ R)
    (A : Matrix (Fin t ⊕ (Fin n × Fin s)) (Fin n × Fin t) ℤ)
    (hA1 : ∀ k i k', A (Sum.inl k) (i, k') = if k = k' then 1 else 0)
    (hA2 : ∀ i a i' b, A (Sum.inr (i, a)) (i', b) = if i = i' then D i a b else 0) :
    (∀ x : Fin n → Fin t → ℤ, (∀ i k, l i k ≤ x i k ∧ x i k ≤ u i k) →
      ∀ k, ∑ i, l i k ≤ ∑ i, x i k ∧ ∑ i, x i k ≤ ∑ i, u i k) ∧
    (∀ k, ∑ i, u i k - ∑ i, l i k ≤ n * R) ∧
    (∀ row, ∑ c, |A row c| ≤ n + t * Δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx k
    exact ⟨Finset.sum_le_sum fun i _ => (hx i k).1, Finset.sum_le_sum fun i _ => (hx i k).2⟩
  · intro k
    rw [← Finset.sum_sub_distrib]
    calc ∑ i, (u i k - l i k) ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ => hR i k
      _ = n * R := by simp
  · intro row
    have hΔ : (0 : ℤ) ≤ Δ := by positivity
    rcases row with k | ⟨i, a⟩
    · have : ∑ c : Fin n × Fin t, |A (Sum.inl k) c| = n := by
        rw [Fintype.sum_prod_type]
        simp [hA1, apply_ite (fun z : ℤ => |z|)]
      rw [this]
      have : (0 : ℤ) ≤ t * Δ := by positivity
      linarith
    · have : ∑ c : Fin n × Fin t, |A (Sum.inr (i, a)) c| = ∑ b, |D i a b| := by
        rw [Fintype.sum_prod_type]
        simp [hA2, apply_ite (fun z : ℤ => |z|)]
      rw [this]
      have : ∑ b, |D i a b| ≤ t * Δ := by
        calc ∑ b, |D i a b| ≤ ∑ _b : Fin t, (Δ : ℤ) := Finset.sum_le_sum fun b _ => hD i a b
          _ = t * Δ := by simp
      have : (0 : ℤ) ≤ n := by positivity
      linarith
