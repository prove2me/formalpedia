-- Prove2me | solution 2 for DistanceKemeny.negative_type_upper_deficit_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:10:10.409621+00:00
-- url     : https://prove2.me/submissions/a7c151b1-0ec7-404d-b330-3cf9bd17d4d6

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem solution (d M : Int) :
    d * (d - M) - 2 * ((d - M) * (d - M)) = (d - M) * (2 * M - d) := by
  have h2dm : 2 * d * M = d * M + d * M := by
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2, Int.add_mul, Int.add_mul, Int.one_mul]
  have e1 : d * (d - M) = d * d - d * M := by rw [Int.mul_sub]
  have e2 : (d - M) * (d - M) = d * d - d * M - d * M + M * M := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm M d]
    omega
  have e3 : (d - M) * (2 * M - d) = 2 * d * M - d * d - 2 * (M * M) + d * M := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : d * (2 * M) = 2 * d * M := by rw [← Int.mul_assoc d 2 M, Int.mul_comm d 2]
    have c2 : M * (2 * M) = 2 * (M * M) := by rw [← Int.mul_assoc M 2 M, Int.mul_comm M 2, Int.mul_assoc 2 M M]
    have c3 : M * d = d * M := Int.mul_comm M d
    rw [c1, c2, c3]; omega
  rw [e1, e2, e3, h2dm]
  omega
