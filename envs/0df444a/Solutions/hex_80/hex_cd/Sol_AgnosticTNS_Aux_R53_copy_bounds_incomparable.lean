-- Prove2me | solution 1 for AgnosticTNS.Aux.R53.copy_bounds_incomparable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:13.02293+00:00
-- url     : https://prove2.me/submissions/be28d9bb-9358-4716-97d7-59496abf1d20

import Mathlib

theorem solution (d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 < C) :
    (∃ (n χ : ℕ) (ε : ℝ), 1 ≤ n ∧ 1 ≤ χ ∧ 0 < ε ∧ ε ≤ 1 ∧
      C * ((n : ℝ) ^ 7 * (χ : ℝ) ^ 12 / ε ^ 12) < (d : ℝ) ^ 4 * (χ : ℝ) ^ 4 * (n : ℝ) ^ 9 / ε ^ 9) ∧
    (∃ (n χ : ℕ) (ε : ℝ), 1 ≤ n ∧ 1 ≤ χ ∧ 0 < ε ∧ ε ≤ 1 ∧
      C * ((d : ℝ) ^ 4 * (χ : ℝ) ^ 4 * (n : ℝ) ^ 9 / ε ^ 9) < (n : ℝ) ^ 7 * (χ : ℝ) ^ 12 / ε ^ 12) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hd)
  constructor
  · refine ⟨⌈C⌉₊ + 1, 1, 1, by omega, le_rfl, one_pos, le_rfl, ?_⟩
    set N : ℝ := ((⌈C⌉₊ + 1 : ℕ) : ℝ) with hN
    have hN1 : C < N := by
      rw [hN]; push_cast; linarith [Nat.le_ceil C]
    have hN0 : 1 ≤ N := by rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈C⌉₊]
    simp only [Nat.cast_one, one_pow, div_one, mul_one]
    have h7 : 0 < N ^ 7 := by positivity
    have : C < (d : ℝ) ^ 4 * N ^ 2 := by nlinarith
    calc C * N ^ 7 < (d : ℝ) ^ 4 * N ^ 2 * N ^ 7 := by nlinarith
      _ = (d : ℝ) ^ 4 * N ^ 9 := by ring
  · refine ⟨1, ⌈C * (d : ℝ) ^ 4⌉₊ + 1, 1, le_rfl, by omega, one_pos, le_rfl, ?_⟩
    set X : ℝ := ((⌈C * (d : ℝ) ^ 4⌉₊ + 1 : ℕ) : ℝ) with hX
    have hX1 : C * (d : ℝ) ^ 4 < X := by
      rw [hX]; push_cast; linarith [Nat.le_ceil (C * (d : ℝ) ^ 4)]
    have hX0 : 1 ≤ X := by rw [hX]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈C * (d : ℝ) ^ 4⌉₊]
    simp only [Nat.cast_one, one_pow, div_one, mul_one, one_mul]
    have h8 : X ≤ X ^ 8 := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 8 := pow_le_pow_right₀ hX0 (by norm_num)
    have h4 : 0 < X ^ 4 := by positivity
    calc C * ((d : ℝ) ^ 4 * X ^ 4) = (C * (d : ℝ) ^ 4) * X ^ 4 := by ring
      _ < X ^ 8 * X ^ 4 := by nlinarith
      _ = X ^ 12 := by ring
