-- Prove2me | solution 1 for Mata2024.Bridges.roundedGridShiftBound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:47:26.398652+00:00
-- url     : https://prove2.me/submissions/712e9c51-f8b4-4d86-a540-4d9b13c5983e

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (δ : ℝ) (hd : 0 < δ) (x : ℝ) :
    let k := Nat.ceil (max x 0/δ)
    let z := (k:ℝ)*δ
    x ≤ z ∧ z-x ≤ δ+|x| := by
  intro k z
  have h1 : max x 0/δ ≤ (k:ℝ) := Nat.le_ceil _
  have h2 : (k:ℝ) < max x 0/δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : max x 0 ≤ z := by
    have := mul_le_mul_of_nonneg_right h1 hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at this
  have h4 : z < max x 0 + δ := by
    have := mul_lt_mul_of_pos_right h2 hd
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at this
    exact this
  refine ⟨le_trans (le_max_left _ _) h3, ?_⟩
  have : max x 0 - x ≤ |x| := by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; linarith
    · rw [max_eq_left h]; linarith [abs_nonneg x]
  linarith
