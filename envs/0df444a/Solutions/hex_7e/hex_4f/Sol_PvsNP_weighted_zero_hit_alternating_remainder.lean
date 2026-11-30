-- Prove2me | solution 1 for PvsNP.weighted_zero_hit_alternating_remainder
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:02:14.925878+00:00
-- url     : https://prove2.me/submissions/5b027f9a-8dfa-4ae5-a7f9-24625fe1a2de

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution {World : Type*}
    (worlds : Finset World) (hits : World → ℕ) (weight : World → ℤ) (depth : ℕ) :
    (∑ j ∈ Finset.range (depth + 1), (-1 : ℤ) ^ j *
      ∑ w ∈ worlds, weight w * (hits w).choose j) =
      (∑ w ∈ worlds.filter (fun w => hits w = 0), weight w) + (-1 : ℤ) ^ depth *
        ∑ w ∈ worlds.filter (fun w => hits w ≠ 0), weight w * (hits w - 1).choose depth := by
  have emptyHits :
      (∑ j ∈ Finset.range (depth + 1), (-1 : ℤ) ^ j * (0 : ℕ).choose j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ nonzero
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero nonzero)]
      simp
    · simp
  have exchange :
      (∑ j ∈ Finset.range (depth + 1), (-1 : ℤ) ^ j *
        ∑ w ∈ worlds, weight w * (hits w).choose j) =
        ∑ w ∈ worlds, weight w *
          ∑ j ∈ Finset.range (depth + 1), (-1 : ℤ) ^ j * (hits w).choose j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [exchange, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  cases hits w with
  | zero =>
      rw [emptyHits]
      simp
  | succ n =>
      rw [Int.alternating_sum_range_choose_eq_choose]
      simp
      ring
