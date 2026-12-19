-- Prove2me | solution 1 for ChoresWMMS.ELB.recipient_cost_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:18:03.370517+00:00
-- url     : https://prove2.me/submissions/f5725779-af6f-4c97-b7a8-566e210cbb86

import Mathlib

open Finset

theorem solution (t i : ℕ) (ht : 1 ≤ t) (hi : 1 ≤ i) (χ μi μ1 : ℝ) (hχ : 0 < χ)
    (hμi : 1 / (χ * (2 : ℝ) ^ (i - 1)) ≤ μi) (hμ1 : (t : ℝ) / χ ≤ μ1) :
    (2 : ℕ) ^ ((i + t - 1) - 1) = 2 ^ (t - 1) * 2 ^ (i - 1) ∧
    (2 : ℝ) ^ (t - 1) * (1 / max ((2 : ℝ) ^ (i - 1)) ((2 : ℝ) ^ ((i + t - 1) - 1)))
      = 1 / (2 : ℝ) ^ (i - 1) ∧
    1 / (2 : ℝ) ^ (i - 1) ≤ χ * μi ∧
    (∑ j ∈ range t, (2 : ℝ) ^ j * (1 / max 1 ((2 : ℝ) ^ j))) = t ∧
    (t : ℝ) ≤ χ * μ1 := by
  have hexp : (i + t - 1) - 1 = (t - 1) + (i - 1) := by omega
  refine ⟨by rw [hexp, pow_add], ?_, ?_, ?_, ?_⟩
  · rw [hexp, pow_add, max_eq_right]
    · field_simp
    · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · have h := mul_le_mul_of_nonneg_left hμi hχ.le
    calc 1 / (2 : ℝ) ^ (i - 1) = χ * (1 / (χ * 2 ^ (i - 1))) := by field_simp
      _ ≤ χ * μi := h
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp
    · intro j _
      rw [max_eq_right (one_le_pow₀ (by norm_num))]
      field_simp
  · have h := mul_le_mul_of_nonneg_left hμ1 hχ.le
    calc (t : ℝ) = χ * (t / χ) := by field_simp
      _ ≤ χ * μ1 := h
