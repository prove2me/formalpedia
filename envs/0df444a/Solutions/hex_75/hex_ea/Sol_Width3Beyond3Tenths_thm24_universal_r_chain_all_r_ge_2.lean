-- Prove2me | solution 1 for Width3Beyond3Tenths.thm24_universal_r_chain_all_r_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:26:15.548624+00:00
-- url     : https://prove2.me/submissions/19964de9-cf64-4cd0-96f0-59d32a6a33f6

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_6b.hex_08.Thm_Width3Beyond3Tenths_int_add_le_add_c
import Theorems.hex_34.hex_69.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_right
import Theorems.hex_78.hex_74.Thm_Width3Beyond3Tenths_int_mul_lt_mul_pos_left
import Theorems.hex_31.hex_c2.Thm_Width3Beyond3Tenths_mul_left_comm

open Width3Beyond3Tenths

theorem solution
    (r d S : Int) (hr : 2 ≤ r) (hS : 0 < S) (hd0 : 0 ≤ d)
    (hr2 : 5 * (d * d + d * S) < 2 * S * S) :
    (2 * r + 1) * (d * d + d * S) < r * S * S := by
  have hdd : 0 ≤ d * d + d * S := int_add_le_add_c (Int.mul_nonneg hd0 hd0) (Int.mul_nonneg hd0 (by omega))
  have h1 : (4 * r + 2) * (d * d + d * S) ≤ (5 * r) * (d * d + d * S) :=
    int_mul_le_mul_nonneg_right hdd (by omega)
  have h2 : r * (5 * (d * d + d * S)) < r * (2 * S * S) :=
    int_mul_lt_mul_pos_left (by omega : 0 < r) hr2
  have e1 : (5 * r) * (d * d + d * S) = r * (5 * (d * d + d * S)) := by
    rw [Int.mul_comm 5 r, Int.mul_assoc]
  have e2 : (4 * r + 2) * (d * d + d * S) = 2 * ((2 * r + 1) * (d * d + d * S)) := by
    have : 4 * r + 2 = 2 * (2 * r + 1) := by omega
    rw [this, Int.mul_assoc]
  have e3 : r * (2 * S * S) = 2 * (r * S * S) := by
    rw [Int.mul_assoc 2 S S, mul_left_comm r 2 (S * S), Int.mul_assoc r S S]
  omega
