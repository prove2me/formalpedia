-- Prove2me | solution 1 for Airr_911T00.hyp_path_n3_th2_gt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:47:54.466633+00:00
-- url     : https://prove2.me/submissions/d7f4e833-1625-431a-a666-74106161d4fa

import Theorems.hex_e5.hex_db.Thm_Airr_911T00_mul_le_mul_both
import Theorems.hex_04.hex_a0.Thm_Airr_911T00_pow2_ge_4d

open Airr_911T00

theorem solution (d : Nat) (hd : 4 ≤ d) :
    2 * (d * d - 2) < 2 ^ d * (d - 2) := by
  by_cases hd4 : d = 4
  · subst hd4; decide
  · by_cases hd5 : d = 5
    · subst hd5; decide
    · have hd6 : 6 ≤ d := by omega
      have h4d : 4 * d ≤ 2 ^ d := pow2_ge_4d d (by omega)
      have hdd : d * 2 ≤ (d - 2) * 4 := by omega
      have hst2 : (d * 2) * d ≤ ((d - 2) * 4) * d := Nat.mul_le_mul_right d hdd
      have hst1 : 2 * (d * d) = (d * 2) * d := by
        rw [← Nat.mul_assoc 2 d d, Nat.mul_comm 2 d]
      have hst3 : ((d - 2) * 4) * d = (4 * d) * (d - 2) := by
        rw [Nat.mul_comm (d - 2) 4, Nat.mul_assoc 4 (d - 2) d, Nat.mul_comm (d - 2) d, ← Nat.mul_assoc 4 d (d - 2)]
      have hpow : (4 * d) * (d - 2) ≤ 2 ^ d * (d - 2) := Nat.mul_le_mul_right (d - 2) h4d
      have hge2 : 2 ≤ d * d := Nat.le_trans (by omega) (mul_le_mul_both (by omega : 2 ≤ d) (by omega : 2 ≤ d))
      omega
