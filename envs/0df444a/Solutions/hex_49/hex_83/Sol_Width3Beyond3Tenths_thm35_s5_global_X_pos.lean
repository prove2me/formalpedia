-- Prove2me | solution 1 for Width3Beyond3Tenths.thm35_s5_global_X_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:29:12.547821+00:00
-- url     : https://prove2.me/submissions/ed35da5a-9527-4ef1-ba6a-dd2691a43872

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_15.hex_96.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_left
import Theorems.hex_34.hex_69.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_right
import Theorems.hex_31.hex_c2.Thm_Width3Beyond3Tenths_mul_left_comm

open Width3Beyond3Tenths

theorem solution
    (S d u v : Int) (hS : 0 < S) (hd0 : 0 ≤ d) (hd : 50000 * d ≤ 15221 * S)
    (_hu0 : 0 ≤ u) (hu1 : u ≤ S) (_hv0 : 0 ≤ v) (hv1 : v ≤ S) :
    0 < (S - d) * S * S - d * u * S - (S - d) * d * v := by
  have h1 : d * u ≤ d * S := int_mul_le_mul_nonneg_left hd0 hu1
  have h2 : d * u * S ≤ d * S * S := int_mul_le_mul_nonneg_right (by omega : 0 ≤ S) h1
  have h3 : (S - d) * d * v ≤ (S - d) * d * S :=
    int_mul_le_mul_nonneg_left (Int.mul_nonneg (by omega) hd0) hv1
  have e1 : (S - d) * S * S - d * S * S - (S - d) * d * S =
      S * (S * S - 3 * (d * S) + d * d) := by
    have c0 : S * S * S = S * (S * S) := Int.mul_assoc S S S
    have c1 : d * S * S = S * (d * S) := Int.mul_comm (d * S) S
    have c2 : (S - d) * S * S = S * (S * S) - S * (d * S) := by
      rw [Int.sub_mul, Int.sub_mul, c0, c1]
    have c3 : (S - d) * d * S = S * (d * S) - S * (d * d) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc S d S, Int.mul_comm (d * d) S]
    have c4 : S * (S * S - 3 * (d * S) + d * d) = S * (S * S) - 3 * (S * (d * S)) + S * (d * d) := by
      rw [Int.mul_add, Int.mul_sub, mul_left_comm S 3 (d * S)]
    omega
  have hdd : 0 ≤ d * d := Int.mul_nonneg hd0 hd0
  have h3d : 50000 * (d * S) ≤ 15221 * (S * S) := by
    have := int_mul_le_mul_nonneg_right (by omega : 0 ≤ S) hd
    rw [Int.mul_assoc, Int.mul_assoc] at this; exact this
  have hSS : 0 < S * S := Int.mul_pos hS hS
  have hinner : 0 < S * S - 3 * (d * S) + d * d := by omega
  have h4 : 0 < (S - d) * S * S - d * S * S - (S - d) * d * S := by
    rw [e1]; exact Int.mul_pos hS hinner
  omega
