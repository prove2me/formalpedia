-- Prove2me | solution 1 for ScreeningFrontiers.loc_binding_ic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:28.985627+00:00
-- url     : https://prove2.me/submissions/b71876fa-57a3-4d16-97e3-2d17c8f08819

import Mathlib

open MeasureTheory Set

theorem solution {β : Type*} (n : ℕ) (t : ℕ → ℝ) (ht : ∀ i j, i < j → j < n → t i < t j)
    (w : β → ℝ → ℝ) (b : ℕ → β)
    (hID : ∀ i j, i ≤ j → j < n → ∀ k l, k ≤ l → l < n →
      w (b j) (t k) - w (b i) (t k) ≤ w (b j) (t l) - w (b i) (t l))
    (hmono : ∀ i < n, ∀ k l, k ≤ l → l < n → w (b i) (t k) ≤ w (b i) (t l)) :
    (∀ i < n, ∀ j < n, w (b j) (t i) - (w (b j) (t j) -
        ∑ k ∈ Finset.range j, (w (b k) (t (k + 1)) - w (b k) (t k))) ≤
        ∑ k ∈ Finset.range i, (w (b k) (t (k + 1)) - w (b k) (t k))) ∧
    (∀ i < n, 0 ≤ ∑ k ∈ Finset.range i, (w (b k) (t (k + 1)) - w (b k) (t k))) ∧
    (∀ i < n, ∑ k ∈ Finset.range i, (w (b k) (t (k + 1)) - w (b k) (t k)) ≤
        w (b i) (t i) - w (b i) (t 0)) := by
  set U : ℕ → ℝ := fun i => ∑ k ∈ Finset.range i, (w (b k) (t (k + 1)) - w (b k) (t k)) with hU
  have hUs : ∀ i, U (i + 1) = U i + (w (b i) (t (i + 1)) - w (b i) (t i)) := by
    intro i; simp only [hU, Finset.sum_range_succ]
  have hU0 : U 0 = 0 := by simp [hU]
  have hA : ∀ d j, j + d < n → w (b j) (t (j + d)) - w (b j) (t j) ≤ U (j + d) - U j := by
    intro d
    induction d with
    | zero => intro j _; simp
    | succ d ih =>
      intro j hj
      have h1 := ih j (by omega)
      have h2 := hID j (j + d) (by omega) (by omega) (j + d) (j + d + 1) (by omega) (by omega)
      rw [show j + (d + 1) = j + d + 1 by omega, hUs]
      linarith
  have hB : ∀ d i, i + d < n →
      U (i + d) - U i ≤ w (b (i + d)) (t (i + d)) - w (b (i + d)) (t i) := by
    intro d
    induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i hi
      have h1 := ih i (by omega)
      have h2 := hID (i + d) (i + d + 1) (by omega) (by omega) i (i + d + 1) (by omega) (by omega)
      rw [show i + (d + 1) = i + d + 1 by omega, hUs]
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj
    show w (b j) (t i) - (w (b j) (t j) - U j) ≤ U i
    rcases le_or_gt j i with hji | hij
    · have := hA (i - j) j (by omega)
      rw [show j + (i - j) = i by omega] at this
      linarith
    · have := hB (j - i) i (by omega)
      rw [show i + (j - i) = j by omega] at this
      linarith
  · intro i hi
    show 0 ≤ U i
    have := hA i 0 (by omega)
    have h2 := hmono 0 (by omega) 0 i (by omega) hi
    simp only [zero_add] at this
    linarith
  · intro i hi
    show U i ≤ w (b i) (t i) - w (b i) (t 0)
    have := hB i 0 (by omega)
    simp only [zero_add] at this
    linarith
