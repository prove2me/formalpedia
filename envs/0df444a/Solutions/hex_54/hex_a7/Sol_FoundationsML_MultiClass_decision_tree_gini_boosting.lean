-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_gini_boosting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:08:25.058907+00:00
-- url     : https://prove2.me/submissions/04928f70-3b1a-4eb4-b466-4c75e8c04883

import Mathlib
import Theorems.hex_75.hex_fd.Thm_FoundationsML_MultiClass_decision_tree_gini_good_leaf
import Theorems.hex_65.hex_34.Thm_FoundationsML_MultiClass_decision_tree_gini_criterion_recurrence

open FoundationsML.MultiClass

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ t → n t ≤ t)
    (w q : (t : ℕ) → Fin (n t) → ℝ) (hw0 : ∀ t l, 0 ≤ w t l) (hw1 : ∀ t, ∑ l, w t l = 1)
    (hq0 : ∀ t l, 0 ≤ q t l) (hq1 : ∀ t l, q t l ≤ 1)
    (hstep : ∀ t, 1 ≤ t → ∀ l : Fin (n t),
      ∑ l', w (t + 1) l' * (4 * q (t + 1) l' * (1 - q (t + 1) l')) ≤
        ∑ l', w t l' * (4 * q t l' * (1 - q t l')) -
          w t l * (16 * γ ^ 2 * (q t l * (1 - q t l)) ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t → (2 : ℝ) ^ (93 / (γ ^ 2 * ε ^ 2)) ≤ (t : ℝ) →
      ∑ l, w t l * min (q t l) (1 - q t l) ≤ ∑ l, w t l * (4 * q t l * (1 - q t l)) ∧
        ∑ l, w t l * (4 * q t l * (1 - q t l)) ≤ ε := by
  set G : ℕ → ℝ := fun t => ∑ l, w t l * (4 * q t l * (1 - q t l)) with hG
  have hG0 : ∀ t, 0 ≤ G t := fun t => Finset.sum_nonneg (fun l _ => mul_nonneg (hw0 t l)
    (by have := hq0 t l; have := hq1 t l; nlinarith))
  have hGle : ∀ t, G t ≤ 1 := by
    intro t
    calc G t ≤ ∑ l, w t l * 1 := Finset.sum_le_sum (fun l _ =>
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2 * q t l - 1)]) (hw0 t l))
      _ = 1 := by simp [hw1]
  have hrec : ∀ t : ℕ, 1 ≤ t → G (t + 1) ≤ G t - γ ^ 2 * G t ^ 3 / (128 * t) := by
    intro t ht
    obtain ⟨_, _, l, _, _, hl⟩ :=
      decision_tree_gini_good_leaf t (n t) ht (hn t ht) (w t) (q t) (hw0 t) (hw1 t)
        (hq0 t) (hq1 t) γ
    have := hstep t ht l
    simp only [hG]
    linarith
  have hmain := decision_tree_gini_criterion_recurrence γ hγ0 hγ1 G hG0 (hGle 1) hrec
  intro ε hε hε1 t ht hthr
  refine ⟨?_, hmain ε hε hε1 t ht hthr⟩
  apply Finset.sum_le_sum; intro l _
  apply mul_le_mul_of_nonneg_left _ (hw0 t l)
  have h0 := hq0 t l; have h1 := hq1 t l
  rcases le_total (q t l) (1 - q t l) with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith
