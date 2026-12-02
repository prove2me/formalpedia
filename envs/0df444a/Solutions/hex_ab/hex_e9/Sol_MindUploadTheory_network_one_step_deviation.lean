-- Prove2me | solution 1 for MindUploadTheory.network_one_step_deviation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:41:10.413637+00:00
-- url     : https://prove2.me/submissions/de713bda-35c9-4913-aa29-44ee6d157400

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem solution (n : Nat) (σ : ℝ → ℝ)
    (hσ : ∀ a c : ℝ, |σ a - σ c| ≤ |a - c|)
    (W W' : Fin n → Fin n → ℝ) (bias x x' : Fin n → ℝ) (ε B d L : ℝ)
    (hW : ∀ i j, |W' i j - W i j| ≤ ε) (hx : ∀ j, |x j| ≤ B)
    (hd : ∀ j, |x' j - x j| ≤ d) (hL : ∀ i, ∑ j, |W' i j| ≤ L) (i : Fin n) :
    |σ (∑ j, W' i j * x' j + bias i) - σ (∑ j, W i j * x j + bias i)| ≤
      L * d + (n : ℝ) * ε * B := by
  -- `i : Fin n` exists, so the hypotheses force `d ≥ 0` and `ε ≥ 0`.
  have hd0 : 0 ≤ d := le_trans (abs_nonneg _) (hd i)
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hW i i)
  -- Split the change of the weighted input into a state part and a weight part.
  have key : (∑ j, W' i j * x' j + bias i) - (∑ j, W i j * x j + bias i)
      = ∑ j, (W' i j * (x' j - x j) + (W' i j - W i j) * x j) := by
    have h1 : ∀ j, W' i j * (x' j - x j) + (W' i j - W i j) * x j
        = W' i j * x' j - W i j * x j := fun j => by ring
    simp only [h1, Finset.sum_sub_distrib]
    ring
  refine le_trans (hσ _ _) ?_
  rw [key]
  calc |∑ j, (W' i j * (x' j - x j) + (W' i j - W i j) * x j)|
      ≤ ∑ j, |W' i j * (x' j - x j) + (W' i j - W i j) * x j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|W' i j| * d + ε * B) := by
        apply Finset.sum_le_sum
        intro j _
        calc |W' i j * (x' j - x j) + (W' i j - W i j) * x j|
            ≤ |W' i j * (x' j - x j)| + |(W' i j - W i j) * x j| := abs_add_le _ _
          _ = |W' i j| * |x' j - x j| + |W' i j - W i j| * |x j| := by
              rw [abs_mul, abs_mul]
          _ ≤ |W' i j| * d + ε * B := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left (hd j) (abs_nonneg _)
              · exact mul_le_mul (hW i j) (hx j) (abs_nonneg _) hε0
    _ = (∑ j, |W' i j|) * d + (n : ℝ) * ε * B := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ L * d + (n : ℝ) * ε * B := by
        have := mul_le_mul_of_nonneg_right (hL i) hd0
        linarith
