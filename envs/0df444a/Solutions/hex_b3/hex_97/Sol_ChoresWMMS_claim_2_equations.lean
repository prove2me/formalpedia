-- Prove2me | solution 1 for ChoresWMMS.claim_2_equations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:14:55.476009+00:00
-- url     : https://prove2.me/submissions/eeac0472-89ac-4144-873a-e319646589e9

import Mathlib

theorem solution :
    (∀ (w : ℝ) (p : ℕ), 0 < w → (3 * w - w / 2 ^ p) / (w / 2 ^ p) = 3 * 2 ^ p - 1) ∧
    (∀ (v : ℝ) (q p : ℕ), 0 < v →
      ((q : ℝ) * v - v / 2 ^ p) / (v / 2 ^ p) = (q : ℝ) * 2 ^ p - 1) ∧
    (∀ p : ℕ, ((3 * 2 ^ p - 1 : ℕ) : ℝ) = 3 * 2 ^ p - 1 ∧ 2 ≤ 3 * 2 ^ p - 1) ∧
    (∀ q p : ℕ, 1 ≤ q → ((q * 2 ^ p - 1 : ℕ) : ℝ) = (q : ℝ) * 2 ^ p - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w p hw
    have : (0 : ℝ) < 2 ^ p := by positivity
    field_simp
  · intro v q p hv
    have : (0 : ℝ) < 2 ^ p := by positivity
    field_simp
  · intro p
    have h : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    refine ⟨?_, by omega⟩
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  · intro q p hq
    have h : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have : 1 ≤ q * 2 ^ p := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [Nat.cast_sub this]; push_cast; ring
