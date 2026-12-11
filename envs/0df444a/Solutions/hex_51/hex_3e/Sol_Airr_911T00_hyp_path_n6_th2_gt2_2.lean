-- Prove2me | solution 2 for Airr_911T00.hyp_path_n6_th2_gt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:49:34.745236+00:00
-- url     : https://prove2.me/submissions/0489179a-b762-4cef-8bd1-a577a49767be

import Theorems.hex_e5.hex_db.Thm_Airr_911T00_mul_le_mul_both
import Theorems.hex_04.hex_a0.Thm_Airr_911T00_pow2_ge_4d

open Airr_911T00

theorem solution (d : Nat) (hd : 4 ≤ d) :
    2 * (d * d * d - 7 * d - 7) < 2 ^ (d + 1) * (d * d - 2 * d - 6) := by
  by_cases hd4 : d = 4
  · subst hd4; decide
  · by_cases hd5 : d = 5
    · subst hd5; decide
    · by_cases hd6 : d = 6
      · subst hd6; decide
      · have hd7 : 7 ≤ d := by omega
        have hpow : 4 * d ≤ 2 ^ d := pow2_ge_4d d (by omega)
        have hpow1 : 8 * d ≤ 2 ^ (d + 1) := by
          have hp : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
          omega
        have h77 : 49 ≤ d * d := mul_le_mul_both hd7 hd7
        have h7d : 7 * d ≤ d * d := Nat.mul_le_mul_right d hd7
        have hquad : d * d ≤ 3 * (d * d - 2 * d - 6) := by omega
        have hlhs : 2 * (d * d * d - 7 * d - 7) < 2 * (d * (d * d)) := by
          have hddd : 49 * 7 ≤ d * d * d := mul_le_mul_both h77 hd7
          have hassoc : d * d * d = d * (d * d) := Nat.mul_assoc d d d
          omega
        have hm1 : 2 * (d * (d * d)) ≤ 2 * (d * (3 * (d * d - 2 * d - 6))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hquad)
        have hm2 : 2 * (d * (3 * (d * d - 2 * d - 6))) = (6 * d) * (d * d - 2 * d - 6) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 * d) 3, Nat.mul_assoc 3 2 d]
        have hm3 : (6 * d) * (d * d - 2 * d - 6) ≤ (8 * d) * (d * d - 2 * d - 6) :=
          Nat.mul_le_mul_right _ (by omega)
        have hm4 : (8 * d) * (d * d - 2 * d - 6) ≤ 2 ^ (d + 1) * (d * d - 2 * d - 6) :=
          Nat.mul_le_mul_right _ hpow1
        omega
