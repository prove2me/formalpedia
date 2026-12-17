-- Prove2me | solution 1 for Sublemma.MO.mo_383109
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:33.696486+00:00
-- url     : https://prove2.me/submissions/58f0de5f-79c4-4e1b-bc5a-9bf4df824ef0

import Mathlib
import Definitions.hex_1a.hex_f1.Def_Sublemma_Rem_mo_383109

set_option autoImplicit false

open Problem
open scoped BigOperators

open Problem

-- Same argument as the merged proof (commit 6a7159c3, Marcus Buffett): write f and the
-- regularized cost in the coordinates i and i.rev, then bound with the cube constraints and a
-- sum of squares.
theorem solution : (∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (p x : Fin n → ℝ),
    minimizes f p → x ∈ cube n → penalty p < penalty x →
    regularized f p < regularized f x) ∧
  (∀ i : Fin 2, ¬ ConvexOn ℝ (cube 2) (exampleCost i) ∧
    (∀ x, minimizes (exampleCost i) x ↔ x = 1) ∧
    (∀ x, minimizes (regularized (exampleCost i)) x ↔ x = exampleOptimum i)) := by
  refine ⟨fun n f p x hp hx h => add_lt_add_of_le_of_lt (hp.2 x hx) h, fun i => ?_⟩
  have hc (j : Fin 2) : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
  have hf (x : Fin 2 → ℝ) : exampleCost i x = -(x i * x i.rev) - x i := by
    fin_cases i <;> norm_num [exampleCost, Fin.rev] <;> ring
  have hr (x : Fin 2 → ℝ) : regularized (exampleCost i) x =
      -(x i * x i.rev) - x i + x i ^ 2 + x i.rev ^ 2 := by
    rw [regularized, hf]; fin_cases i <;> norm_num [penalty, Fin.sum_univ_two, Fin.rev] <;> ring
  have h1 : (1 : Fin 2 → ℝ) ∈ cube 2 := ⟨zero_le_one, le_rfl⟩
  have hz : exampleOptimum i i = 2 / 3 ∧ exampleOptimum i i.rev = 1 / 3 := by
    fin_cases i <;> simp [exampleOptimum]
  have hzc : exampleOptimum i ∈ cube 2 := by
    constructor <;> intro j <;> simp only [exampleOptimum] <;> split_ifs <;> norm_num
  refine ⟨fun h => ?_, fun x => ⟨fun hx => ?_, ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have := h.2 (⟨le_rfl, zero_le_one⟩ : (0 : Fin 2 → ℝ) ∈ cube 2) h1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [exampleCost] at this
  · have := hx.2 1 h1
    rw [hf x, hf 1] at this
    have := hx.1.1 i; have := hx.1.1 i.rev; have := hx.1.2 i; have := hx.1.2 i.rev
    funext j; rcases hc j with rfl | rfl <;> simp at * <;> nlinarith
  · rintro rfl
    refine ⟨h1, fun y hy => ?_⟩
    rw [hf 1, hf y]
    have : y i * y i.rev ≤ y i ∧ y i ≤ 1 :=
      ⟨by simpa using mul_le_mul_of_nonneg_left (hy.2 i.rev) (hy.1 i), hy.2 i⟩
    norm_num; linarith
  · have := hx.2 _ hzc
    rw [hr x, hr _, hz.1, hz.2] at this
    have : x i = 2 / 3 ∧ x i.rev = 1 / 3 := by
      constructor <;> nlinarith [sq_nonneg (x i - 2 / 3 - (x i.rev - 1 / 3)),
        sq_nonneg (x i - 2 / 3), sq_nonneg (x i.rev - 1 / 3)]
    funext j; rcases hc j with rfl | rfl <;> simp [hz, this]
  · rintro rfl
    refine ⟨hzc, fun y _ => ?_⟩
    rw [hr y, hr _, hz.1, hz.2]
    nlinarith [sq_nonneg (y i - 2 / 3 - (y i.rev - 1 / 3)), sq_nonneg (y i - 2 / 3),
      sq_nonneg (y i.rev - 1 / 3)]
