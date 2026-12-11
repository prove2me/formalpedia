-- Prove2me | solution 1 for Airr_911T00.hyp_path_n6_th1_gt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:49:17.925455+00:00
-- url     : https://prove2.me/submissions/f7381535-accf-4ed4-94f7-3f144439ea3d

import Theorems.hex_e5.hex_db.Thm_Airr_911T00_mul_le_mul_both
import Theorems.hex_04.hex_a0.Thm_Airr_911T00_pow2_ge_4d

open Airr_911T00

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 * (d * d * d + 4 * d * d - 4 * d - 8) < 2 ^ (d + 2) * (d * d + 2 * d - 6) := by
  by_cases hd3 : d = 3
  · subst hd3; decide
  · by_cases hd4 : d = 4
    · subst hd4; decide
    · have hd5 : 5 ≤ d := by omega
      have hpow : 4 * d ≤ 2 ^ d := pow2_ge_4d d (by omega)
      have hpow2 : 16 * d ≤ 2 ^ (d + 2) := by
        have hp1 : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
        have hp2 : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
        omega
      have hquad : d * d + 4 * d ≤ 4 * (d * d + 2 * d - 6) := by
        have h55 : 25 ≤ d * d := mul_le_mul_both hd5 hd5
        omega
      have heq1 : d * d * d + 4 * d * d = d * (d * d + 4 * d) := by
        rw [Nat.mul_add, Nat.mul_assoc d d d, Nat.mul_assoc 4 d d, Nat.mul_left_comm d 4 d]
      have hrhs1 : 2 * (d * (d * d + 4 * d)) ≤ 2 * (d * (4 * (d * d + 2 * d - 6))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hquad)
      have hrhs2 : 2 * (d * (4 * (d * d + 2 * d - 6))) = (8 * d) * (d * d + 2 * d - 6) := by
        rw [← Nat.mul_assoc 2 d _, ← Nat.mul_assoc (2 * d) 4 _, Nat.mul_comm (2 * d) 4, Nat.mul_assoc 4 2 d]
      have hpos : 1 ≤ d * d + 2 * d - 6 := by
        have h55 : 25 ≤ d * d := mul_le_mul_both hd5 hd5
        omega
      have hlt : (8 * d) * (d * d + 2 * d - 6) < (16 * d) * (d * d + 2 * d - 6) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos
      have hpow_end : (16 * d) * (d * d + 2 * d - 6) ≤ 2 ^ (d + 2) * (d * d + 2 * d - 6) :=
        Nat.mul_le_mul_right _ hpow2
      omega
