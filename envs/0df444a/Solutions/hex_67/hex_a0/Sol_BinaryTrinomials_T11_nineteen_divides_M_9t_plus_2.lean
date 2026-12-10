-- Prove2me | solution 1 for BinaryTrinomials.T11_nineteen_divides_M_9t_plus_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:53:11.940235+00:00
-- url     : https://prove2.me/submissions/46fe08c5-0d91-4780-9712-a6f2146fb426

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Mathlib

open BinaryTrinomials

theorem pow4_eq (k : Nat) : pow4 k = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow4, ih, Nat.pow_succ]; omega

theorem solution (t : Nat) : M_mod (9 * t + 2) % 19 = 0 := by
  unfold M_mod
  rw [pow4_eq, Nat.pow_add, Nat.pow_mul]
  have h : (4 ^ 9) ^ t % 19 = 1 := by
    rw [Nat.pow_mod]; norm_num
  omega
