-- Prove2me | solution 2 for StabilizerExtentGeometry.norrell_all_n_rref_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:09:00.720004+00:00
-- url     : https://prove2.me/submissions/4fd85cef-0cb8-4204-a4d0-c05086db4959

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution (n k : Nat) (hk : k ≤ n) :
    4 ^ k * 3 ^ (n - k) ≤ 4 ^ n := by
  have h1 : 3 ^ (n - k) ≤ 4 ^ (n - k) := Nat.pow_le_pow_left (by decide) (n - k)
  have h2 : 4 ^ k * 3 ^ (n - k) ≤ 4 ^ k * 4 ^ (n - k) := Nat.mul_le_mul_left _ h1
  rw [← Nat.pow_add, Nat.add_sub_of_le hk] at h2
  exact h2
