-- Prove2me | solution 2 for BinaryTrinomials.pow4_eq_pow2_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:10:21.174636+00:00
-- url     : https://prove2.me/submissions/977deaad-9b29-45cb-b663-3a5d48a92701

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (k : Nat) : pow4 k = npow 2 k * npow 2 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show 4 * pow4 k = (2 * npow 2 k) * (2 * npow 2 k)
    rw [ih]
    have h1 : (2 * npow 2 k) * (2 * npow 2 k) = 4 * (npow 2 k * npow 2 k) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (npow 2 k) 2 (npow 2 k), ← Nat.mul_assoc]
    exact h1.symm
