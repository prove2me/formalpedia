-- Prove2me | solution 1 for BinaryTrinomials.T10_thirteen_divides_M_6t_plus_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:53:13.217193+00:00
-- url     : https://prove2.me/submissions/3b44f508-86ce-43e5-9e34-4d7ac1c30b34

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Mathlib

open BinaryTrinomials

theorem pow4_eq (k : Nat) : pow4 k = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow4, ih, Nat.pow_succ]; omega

theorem solution (t : Nat) : M_mod (6 * t + 5) % 13 = 0 := by
  unfold M_mod
  rw [pow4_eq, Nat.pow_add, Nat.pow_mul]
  have h : (4 ^ 6) ^ t % 13 = 1 := by
    rw [Nat.pow_mod]; norm_num
  omega
