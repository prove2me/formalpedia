-- Prove2me | solution 1 for ShapleyFair.corollary_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:44:12.637987+00:00
-- url     : https://prove2.me/submissions/eb4cc870-828f-4c21-a4a9-86aaa1216554

import Theorems.hex_c5.hex_b9.Thm_ShapleyFair_lemma_4_2

open Finset ShapleyFair

theorem solution {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hsorted : Antitone a) :
    ∀ i, itemShapley a i =
      (a i - nextValue a i) / (i.1 + 1 : ℝ) +
        if h : i.1 + 1 < n then itemShapley a ⟨i.1 + 1, h⟩ else 0 := by
  intro i
  have h42 := lemma_4_2 hn a ha0 hsorted
  rw [h42 i]
  unfold itemShapleyClosedForm
  have hsplit : ∀ t : Fin n, (if i.1 ≤ t.1 then (a t - nextValue a t) / (t.1 + 1 : ℝ) else 0) =
      (if t = i then (a t - nextValue a t) / (t.1 + 1 : ℝ) else 0) +
      (if i.1 + 1 ≤ t.1 then (a t - nextValue a t) / (t.1 + 1 : ℝ) else 0) := by
    intro t
    by_cases h1 : t = i
    · subst h1; simp
    · have : t.1 ≠ i.1 := fun h => h1 (Fin.ext h)
      by_cases h2 : i.1 ≤ t.1
      · rw [if_pos h2, if_neg h1, if_pos (by omega)]; ring
      · rw [if_neg h2, if_neg h1, if_neg (by omega)]; ring
  rw [sum_congr rfl (fun t _ => hsplit t), sum_add_distrib, sum_ite_eq' univ i]
  simp only [mem_univ, if_true]
  congr 1
  split_ifs with h
  · rw [h42, itemShapleyClosedForm]
  · apply sum_eq_zero; intro t _; rw [if_neg (by omega)]
