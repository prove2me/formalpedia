-- Prove2me | solution 1 for BinaryTrinomials.T12_strict_composite_seven_family
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:55:04.016915+00:00
-- url     : https://prove2.me/submissions/cf9f7695-65ef-412d-8e46-d9115abdbbce

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Mathlib

open BinaryTrinomials

theorem pow4_eq (k : Nat) : pow4 k = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow4, ih, Nat.pow_succ]; omega

theorem solution (t : Nat) (ht : 1 ≤ t) :
    7 < M_mod (3 * t + 1) ∧ M_mod (3 * t + 1) % 7 = 0 := by
  unfold M_mod
  rw [pow4_eq, Nat.pow_add, Nat.pow_mul]
  have h : (4 ^ 3) ^ t % 7 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h2 : 4 ^ 3 ≤ (4 ^ 3) ^ t := Nat.le_self_pow (by omega) _
  constructor <;> omega
