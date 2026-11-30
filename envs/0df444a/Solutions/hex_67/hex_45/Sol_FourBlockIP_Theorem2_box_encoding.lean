-- Prove2me | solution 1 for FourBlockIP.Theorem2.box_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:35:30.575309+00:00
-- url     : https://prove2.me/submissions/13acf22b-dc31-40b6-a744-b13903066555

import Mathlib

theorem solution {p : ℕ} (l0 u0 : Fin p → ℤ) (ρ : ℝ) (hρ : ∀ j, ((u0 j - l0 j : ℤ) : ℝ) ≤ ρ) :
    ∃ (V : Matrix (Fin p ⊕ Fin p) (Fin p) ℤ) (w : Fin p ⊕ Fin p → ℤ),
      (∀ y : Fin p → ℝ, (∀ i, ∑ j, (V i j : ℝ) * y j ≤ w i) ↔ ∀ j, (l0 j : ℝ) ≤ y j ∧ y j ≤ u0 j) ∧
      (∀ y : Fin p → ℝ, (∀ i, ∑ j, (V i j : ℝ) * y j ≤ w i) → ∀ j, |y j - l0 j| ≤ ρ) := by
  let V : Matrix (Fin p ⊕ Fin p) (Fin p) ℤ := fun i j =>
    match i with
    | Sum.inl k => if k = j then 1 else 0
    | Sum.inr k => if k = j then -1 else 0
  let w : Fin p ⊕ Fin p → ℤ := fun i =>
    match i with
    | Sum.inl k => u0 k
    | Sum.inr k => -l0 k
  have hl : ∀ (y : Fin p → ℝ) (k : Fin p), ∑ j, (V (Sum.inl k) j : ℝ) * y j = y k := by
    intro y k
    simp [V]
  have hr : ∀ (y : Fin p → ℝ) (k : Fin p), ∑ j, (V (Sum.inr k) j : ℝ) * y j = - y k := by
    intro y k
    simp [V, apply_ite (fun z : ℤ => (z : ℝ))]
  have key : ∀ y : Fin p → ℝ, (∀ i, ∑ j, (V i j : ℝ) * y j ≤ w i) ↔
      ∀ j, (l0 j : ℝ) ≤ y j ∧ y j ≤ u0 j := by
    intro y
    constructor
    · intro h j
      have h1 := h (Sum.inl j)
      have h2 := h (Sum.inr j)
      rw [hl] at h1
      rw [hr] at h2
      simp only [w, Int.cast_neg] at h1 h2
      exact ⟨by linarith, h1⟩
    · intro h i
      rcases i with k | k
      · rw [hl]; simpa [w] using (h k).2
      · rw [hr]; simp only [w, Int.cast_neg]; linarith [(h k).1]
  refine ⟨V, w, key, ?_⟩
  intro y hy j
  have hb := (key y).1 hy j
  have := hρ j
  push_cast at this
  rw [abs_of_nonneg (by linarith [hb.1])]
  linarith [hb.2]
