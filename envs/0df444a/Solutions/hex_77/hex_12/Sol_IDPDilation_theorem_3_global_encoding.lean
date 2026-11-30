-- Prove2me | solution 1 for IDPDilation.theorem_3_global_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:06:02.170787+00:00
-- url     : https://prove2.me/submissions/4fac72fd-33cb-460b-b047-a31835c8ec7a

import Mathlib

theorem solution {n r s t : ℕ} (B : Matrix (Fin r) (Fin t) ℤ)
    (D : Fin n → Matrix (Fin s) (Fin t) ℤ) (b0 : Fin r → ℤ) (b : Fin n → Fin s → ℤ)
    (l u : Fin n → Fin t → ℤ) :
    (∀ x : Fin n → Fin t → ℤ,
      ((∑ i, B.mulVec (x i) = b0) ∧ ∀ i, (D i).mulVec (x i) = b i) ↔
        ∃ y : Fin t → ℤ, -y + ∑ i, x i = 0 ∧ (∀ i, (D i).mulVec (x i) = b i) ∧ B.mulVec y = b0) ∧
    ∃ (V : Matrix ((Fin t ⊕ Fin t) ⊕ (Fin r ⊕ Fin r)) (Fin t) ℤ)
      (w : (Fin t ⊕ Fin t) ⊕ (Fin r ⊕ Fin r) → ℤ),
      (∀ y : Fin t → ℤ, (∀ q, V.mulVec y q ≤ w q) ↔
        ((∀ k, ∑ i, l i k ≤ y k ∧ y k ≤ ∑ i, u i k) ∧ B.mulVec y = b0)) ∧
      ∀ x : Fin n → Fin t → ℤ, (∀ i k, l i k ≤ x i k ∧ x i k ≤ u i k) →
        ∑ i, B.mulVec (x i) = b0 → ∀ q, V.mulVec (∑ i, x i) q ≤ w q := by
  have hsum : ∀ x : Fin n → Fin t → ℤ, ∑ i, B.mulVec (x i) = B.mulVec (∑ i, x i) := by
    intro x
    rw [Matrix.mulVec_sum]
  refine ⟨?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨∑ i, x i, by simp, h2, by rw [← hsum]; exact h1⟩
    · rintro ⟨y, hy, h2, h3⟩
      have : y = ∑ i, x i := by
        have := congrArg (fun v => v + y) hy
        simpa [add_comm] using this.symm
      subst this
      exact ⟨by rw [hsum]; exact h3, h2⟩
  · let V : Matrix ((Fin t ⊕ Fin t) ⊕ (Fin r ⊕ Fin r)) (Fin t) ℤ := fun q j =>
      match q with
      | Sum.inl (Sum.inl k) => if k = j then 1 else 0
      | Sum.inl (Sum.inr k) => if k = j then -1 else 0
      | Sum.inr (Sum.inl a) => B a j
      | Sum.inr (Sum.inr a) => -B a j
    let w : (Fin t ⊕ Fin t) ⊕ (Fin r ⊕ Fin r) → ℤ := fun q =>
      match q with
      | Sum.inl (Sum.inl k) => ∑ i, u i k
      | Sum.inl (Sum.inr k) => -∑ i, l i k
      | Sum.inr (Sum.inl a) => b0 a
      | Sum.inr (Sum.inr a) => -b0 a
    have e1 : ∀ y k, V.mulVec y (Sum.inl (Sum.inl k)) = y k := by
      intro y k; simp [V, Matrix.mulVec, dotProduct]
    have e2 : ∀ y k, V.mulVec y (Sum.inl (Sum.inr k)) = -y k := by
      intro y k; simp [V, Matrix.mulVec, dotProduct]
    have e3 : ∀ y a, V.mulVec y (Sum.inr (Sum.inl a)) = B.mulVec y a := by
      intro y a; simp [V, Matrix.mulVec, dotProduct]
    have e4 : ∀ y a, V.mulVec y (Sum.inr (Sum.inr a)) = -B.mulVec y a := by
      intro y a; simp [V, Matrix.mulVec, dotProduct]
    have key : ∀ y : Fin t → ℤ, (∀ q, V.mulVec y q ≤ w q) ↔
        ((∀ k, ∑ i, l i k ≤ y k ∧ y k ≤ ∑ i, u i k) ∧ B.mulVec y = b0) := by
      intro y
      constructor
      · intro h
        refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
        · have := h (Sum.inl (Sum.inr k)); rw [e2] at this; simp only [w] at this; linarith
        · have := h (Sum.inl (Sum.inl k)); rw [e1] at this; exact this
        · funext a
          have h3 := h (Sum.inr (Sum.inl a)); rw [e3] at h3
          have h4 := h (Sum.inr (Sum.inr a)); rw [e4] at h4
          simp only [w] at h3 h4
          linarith
      · rintro ⟨hb, hB⟩ q
        rcases q with (k | k) | (a | a)
        · rw [e1]; exact (hb k).2
        · rw [e2]; simp only [w]; linarith [(hb k).1]
        · rw [e3, hB]
        · rw [e4, hB]
    refine ⟨V, w, key, ?_⟩
    intro x hx hB
    rw [key]
    refine ⟨fun k => ⟨?_, ?_⟩, by rw [← hsum]; exact hB⟩
    · rw [Finset.sum_apply]; exact Finset.sum_le_sum fun i _ => (hx i k).1
    · rw [Finset.sum_apply]; exact Finset.sum_le_sum fun i _ => (hx i k).2
