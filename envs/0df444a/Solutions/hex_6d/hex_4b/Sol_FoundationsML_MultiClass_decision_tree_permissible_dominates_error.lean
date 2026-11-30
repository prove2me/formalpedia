-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_permissible_dominates_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:45.967131+00:00
-- url     : https://prove2.me/submissions/53e84f44-7028-4067-9e30-0736e27a4028

import Mathlib

theorem solution (G : ℝ → ℝ) (hsym : ∀ x ∈ Set.Icc (0:ℝ) 1, G x = G (1 - x))
    (h12 : G (1 / 2) = 1) (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) G) :
    (∀ q ∈ Set.Icc (0:ℝ) 1, 2 * min q (1 - q) ≤ G q) ∧
    (∀ (n : ℕ) (w q : Fin n → ℝ), (∀ l, 0 ≤ w l) → (∀ l, q l ∈ Set.Icc (0:ℝ) 1) →
      ∑ l, w l * min (q l) (1 - q l) ≤ ∑ l, w l * G (q l)) := by
  have hhalf : ∀ m : ℝ, 0 ≤ m → m ≤ 1 / 2 → 2 * m ≤ G m := by
    intro m hm0 hm1
    have := hconc.2 (show (0:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (show (0:ℝ) ≤ 1 - 2 * m by linarith) (show (0:ℝ) ≤ 2 * m by linarith) (by ring)
    simp only [smul_eq_mul, h0, h12, mul_zero, zero_add, mul_one] at this
    have e : 2 * m * (1 / 2) = m := by ring
    rw [e] at this
    exact this
  have hmain : ∀ q ∈ Set.Icc (0:ℝ) 1, 2 * min q (1 - q) ≤ G q := by
    intro q hq
    obtain ⟨hq0, hq1⟩ := hq
    rcases le_total q (1 - q) with h | h
    · rw [min_eq_left h]; exact hhalf q hq0 (by linarith)
    · rw [min_eq_right h, hsym q ⟨hq0, hq1⟩]; exact hhalf (1 - q) (by linarith) (by linarith)
  refine ⟨hmain, ?_⟩
  intro n w q hw hq
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hw l)
  have h2 := hmain (q l) (hq l)
  have : 0 ≤ min (q l) (1 - q l) := le_min (hq l).1 (by linarith [(hq l).2])
  linarith
