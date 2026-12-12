-- Prove2me | solution 1 for CliffordSchurWeyl.thm28_ccz_unique_perfect_square_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:34:21.313679+00:00
-- url     : https://prove2.me/submissions/3c1512b1-db7e-4a08-bf6f-a095c5904315

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq

open CliffordSchurWeyl

theorem solution (d : Int) :
    (d * d * d * d + (d - 1) * ((d - 4) * (d - 4) * ((d - 4) * (d - 4)) + 128 * (d - 2)) -
     3 * (d * d * d * d) + 2 * (d * d * d)) =
    d * (d - 1) * (d - 2) * ((d - 8) * (d - 8)) := by
  have h4 : (d - 4) * (d - 4) = d * d - 8 * d + 16 := by
    rw [mul_sub_sq d 4]; omega
  have h8 : (d - 8) * (d - 8) = d * d - 16 * d + 64 := by
    rw [mul_sub_sq d 8]; omega
  rw [h4, h8]
  have lhs_fac :
      d * d * d * d + (d - 1) * ((d * d - 8 * d + 16) * (d * d - 8 * d + 16) + 128 * (d - 2)) -
      3 * (d * d * d * d) + 2 * (d * d * d) =
      (d - 1) * ((d * d - 8 * d + 16) * (d * d - 8 * d + 16) + 128 * (d - 2) - 2 * (d * d * d)) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul]
    have c1 : d * (2 * (d * d * d)) = 2 * (d * d * d * d) := by ac_rfl
    rw [c1]; omega
  have inner_eq :
      (d * d - 8 * d + 16) * (d * d - 8 * d + 16) + 128 * (d - 2) - 2 * (d * d * d) =
      d * (d - 2) * (d * d - 16 * d + 64) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have c1 : (d * d) * (d * d) = d * d * d * d := by ac_rfl
    have c2 : (d * d) * (8 * d) = 8 * (d * d * d) := by ac_rfl
    have c3 : (8 * d) * (d * d) = 8 * (d * d * d) := by ac_rfl
    have c4 : (8 * d) * (8 * d) = 64 * (d * d) := by rw [mul_cp]; rfl
    have c5 : (d * d) * 16 = 16 * (d * d) := by ac_rfl
    have c7 : d * d * (16 * d) = 16 * (d * d * d) := by ac_rfl
    have c8 : d * d * 64 = 64 * (d * d) := by ac_rfl
    have c9 : d * 2 * (d * d) = 2 * (d * d * d) := by ac_rfl
    have c10 : d * 2 * (16 * d) = 32 * (d * d) := by
      calc d * 2 * (16 * d) = (2 * 16) * (d * d) := by ac_rfl
        _ = 32 * (d * d) := rfl
    rw [c1, c2, c3, c4, c5, c7, c8, c9, c10]; omega
  rw [lhs_fac, inner_eq]
  ac_rfl
