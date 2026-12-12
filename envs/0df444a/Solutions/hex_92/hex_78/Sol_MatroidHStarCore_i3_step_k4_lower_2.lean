-- Prove2me | solution 2 for MatroidHStarCore.i3_step_k4_lower
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:40:55.827008+00:00
-- url     : https://prove2.me/submissions/1d73ace9-e31f-4a2b-a40c-5719f6f3a394

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (hn : 59 ≤ n) :
    3 * (n + 1) ^ 2 < 5 * n ^ 2 ∧ (n + 1) ^ 2 < 2 * (n - 2) ^ 2 := by
  have h1 : (n + 1) ^ 2 = (n + 1) * (n + 1) := by simp [Nat.pow_succ]
  have h2 : n ^ 2 = n * n := by simp [Nat.pow_succ]
  have h3 : (n - 2) ^ 2 = (n - 2) * (n - 2) := by simp [Nat.pow_succ]
  rw [h1, h2, h3]
  constructor
  · have hm : 59 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have he : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [he]; omega
  · have hsub : n = (n - 2) + 2 := by omega
    have hge : 57 ≤ n - 2 := by omega
    have hm : 57 * (n - 2) ≤ (n - 2) * (n - 2) := Nat.mul_le_mul_right (n - 2) hge
    have he : (n + 1) * (n + 1) = (n - 2) * (n - 2) + 6 * (n - 2) + 9 := by
      have : n + 1 = (n - 2) + 3 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [he]; omega
