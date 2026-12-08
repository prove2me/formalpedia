-- Prove2me | solution 1 for BlockCutTreeSNFCore.thm4_homogeneous_m2_strict_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:48:51.526728+00:00
-- url     : https://prove2.me/submissions/de24f28a-1d55-4517-b011-5ced4f1ccb9d

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem solution (b : Nat) (hb : 2 <= b) :
    (b + 1) * ((b + 1) + 2 * (b - 1)) < 4 * (b * b) := by
  have h2 : (b + 1) + 2 * (b - 1) = 3 * b - 1 := by omega
  rw [h2]
  have h3 : (b + 1) * (3 * b - 1) + (b + 1) = (b + 1) * (3 * b) := by
    rw [← Nat.mul_add_one]
    have : 3 * b - 1 + 1 = 3 * b := by omega
    rw [this]
  have h4 : (b + 1) * (3 * b) = 3 * (b * b) + 3 * b := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm b 3 b]
  have hsq : 2 * b <= b * b := Nat.mul_le_mul_right b hb
  omega
