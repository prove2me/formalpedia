-- Prove2me | solution 2 for DistanceKemeny.kmm_exact_kemeny_excess_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:11:56.395337+00:00
-- url     : https://prove2.me/submissions/af5fe040-6a7a-49a8-ae98-1117f38ca81b

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem solution (m : Int) :
    3 * (3 * m - 2) + 2 * (2 * m - 2) * (3 * m - 2) - 6 * m * (2 * m - 2) = m + 2 := by
  have e1 : 2 * (2 * m - 2) * (3 * m - 2) = 12 * (m * m) - 20 * m + 8 := by
    have a1 : 2 * (2 * m - 2) = 4 * m - 4 := by omega
    rw [a1, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : 4 * m * (3 * m) = 12 * (m * m) := by
      rw [Int.mul_assoc 4 m (3 * m), Int.mul_left_comm m 3 m, ← Int.mul_assoc 4 3 (m * m)]; rfl
    have c2 : 4 * m * 2 = 8 * m := by rw [Int.mul_comm (4 * m) 2, ← Int.mul_assoc 2 4 m]; rfl
    have c3 : 4 * (3 * m) = 12 * m := by rw [← Int.mul_assoc 4 3 m]; rfl
    rw [c1, c2, c3]; omega
  have e2 : 6 * m * (2 * m - 2) = 12 * (m * m) - 12 * m := by
    rw [Int.mul_sub]
    have c1 : 6 * m * (2 * m) = 12 * (m * m) := by
      rw [Int.mul_assoc 6 m (2 * m), Int.mul_left_comm m 2 m, ← Int.mul_assoc 6 2 (m * m)]; rfl
    have c2 : 6 * m * 2 = 12 * m := by rw [Int.mul_comm (6 * m) 2, ← Int.mul_assoc 2 6 m]; rfl
    rw [c1, c2]
  rw [e1, e2]
  omega
