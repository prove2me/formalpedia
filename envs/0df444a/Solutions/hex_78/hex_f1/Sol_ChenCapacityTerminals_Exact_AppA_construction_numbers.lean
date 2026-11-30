-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.construction_numbers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:00:11.179834+00:00
-- url     : https://prove2.me/submissions/59999062-c935-4f00-b497-6d4984efe18e

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution (k d b W A : ℕ) (hk : 128 ≤ k) (hd : d = 4 * k) (hb : b = d - 1)
    (hW : W = (range 64).sum fun j => d + (2 * j + 1)) (hA : A = b * W - 64) :
    W = 64 * d + 4096 ∧ k * A < b ^ 2 * W ∧ 32 * (b * (d + 127)) < A ∧
      k * A / (16 * d) + 1 = A / 64 + 1 ∧ 32 * (A / 64 + 1) ≤ A ∧
      k * A < 16 * d * (k * A / (16 * d) + 1) := by
  have hW' : W = 64 * d + 4096 := by
    rw [hW, sum_add_distrib, sum_const, card_range, smul_eq_mul]
    have : (range 64).sum (fun j => 2 * j + 1) = 4096 := by decide
    rw [this]
  have hb1 : 511 ≤ b := by omega
  have hbd : b + 1 = d := by omega
  clear hW
  subst hW'
  have hbig : 64 * 32 + 64 ≤ b * (64 * d + 4096) := by nlinarith
  have hA' : A + 64 = b * (64 * d + 4096) := by omega
  clear hA
  have he : k * A / (16 * d) = A / 64 := by
    rw [hd, show 16 * (4 * k) = k * 64 by ring, Nat.mul_div_mul_left _ _ (by omega)]
  refine ⟨rfl, ?_, ?_, by rw [he], ?_, ?_⟩
  · have hkb : k < b := by omega
    calc k * A ≤ k * (b * (64 * d + 4096)) := Nat.mul_le_mul_left _ (by omega)
      _ < b * (b * (64 * d + 4096)) := Nat.mul_lt_mul_of_pos_right hkb (by positivity)
      _ = b ^ 2 * (64 * d + 4096) := by ring
  · have : 32 * (b * (d + 127)) + 64 < b * (64 * d + 4096) := by nlinarith
    omega
  · have h1 : 64 * (A / 64) ≤ A := Nat.mul_div_le A 64
    omega
  · rw [he]
    have h1 : A < 64 * (A / 64 + 1) := Nat.lt_mul_div_succ A (by norm_num)
    have : k * A < k * (64 * (A / 64 + 1)) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    calc k * A < k * (64 * (A / 64 + 1)) := this
      _ = 16 * d * (A / 64 + 1) := by rw [hd]; ring
