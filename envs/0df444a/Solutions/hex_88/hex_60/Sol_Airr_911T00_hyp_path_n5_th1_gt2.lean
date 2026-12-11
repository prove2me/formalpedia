-- Prove2me | solution 1 for Airr_911T00.hyp_path_n5_th1_gt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:48:44.473803+00:00
-- url     : https://prove2.me/submissions/af5cd4c9-602e-40d7-9d7a-be0325a2a1a1

import Theorems.hex_e5.hex_db.Thm_Airr_911T00_mul_le_mul_both
import Theorems.hex_04.hex_a0.Thm_Airr_911T00_pow2_ge_4d

open Airr_911T00

theorem solution (d : Nat) (hd : 3 ≤ d) :
    4 * (3 * d * d - 4) < 2 ^ d * (d * d + 16 * d - 20) := by
  by_cases hd3 : d = 3
  · subst hd3; decide
  · by_cases hd4 : d = 4
    · subst hd4; decide
    · have hd5 : 5 ≤ d := by omega
      have h16 : 16 ≤ 2 ^ d := by
        have h4d : 4 * d ≤ 2 ^ d := pow2_ge_4d d (by omega)
        omega
      have hge1 : 12 * (d * d) < 16 * (d * d) := by
        have hdd0 : 1 ≤ d * d := mul_le_mul_both (by omega : 1 ≤ d) (by omega : 1 ≤ d)
        omega
      have hge2 : 16 * (d * d) ≤ 16 * (d * d + 16 * d - 20) := Nat.mul_le_mul_left 16 (by omega)
      have hge3 : 16 * (d * d + 16 * d - 20) ≤ 2 ^ d * (d * d + 16 * d - 20) :=
        Nat.mul_le_mul_right _ h16
      have heq1 : 4 * (3 * d * d) = 12 * (d * d) := by
        rw [Nat.mul_assoc 3 d d, ← Nat.mul_assoc 4 3 (d * d)]
      have hdd : 4 ≤ 3 * d * d := by
        have hdd0 : 25 ≤ d * d := mul_le_mul_both hd5 hd5
        rw [Nat.mul_assoc]
        omega
      omega
