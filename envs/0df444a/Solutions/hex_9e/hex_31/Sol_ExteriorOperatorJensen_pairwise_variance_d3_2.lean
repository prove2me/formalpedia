-- Prove2me | solution 2 for ExteriorOperatorJensen.pairwise_variance_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:06:43.272237+00:00
-- url     : https://prove2.me/submissions/1b7ed86e-3492-49c1-9802-e7d78eeed1b8

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (a1 a2 a3 r : Int) (hsum : a1 + a2 + a3 = r) :
    9 * ((a1 - a2) * (a1 - a2) + (a2 - a3) * (a2 - a3) + (a3 - a1) * (a3 - a1))
    = 3 * ((3 * a1 - r) * (3 * a1 - r) + (3 * a2 - r) * (3 * a2 - r) + (3 * a3 - r) * (3 * a3 - r)) := by
  subst hsum
  have e1 : (a1 - a2) * (a1 - a2) = a1 * a1 + a2 * a2 - 2 * (a1 * a2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a2 a1]; omega
  have e2 : (a2 - a3) * (a2 - a3) = a2 * a2 + a3 * a3 - 2 * (a2 * a3) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a3 a2]; omega
  have e3 : (a3 - a1) * (a3 - a1) = a3 * a3 + a1 * a1 - 2 * (a3 * a1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a1 a3]; omega
  have s1 : (3 * a1 - (a1 + a2 + a3)) = (a1 - a2) + (a1 - a3) := by omega
  have s2 : (3 * a2 - (a1 + a2 + a3)) = (a2 - a1) + (a2 - a3) := by omega
  have s3 : (3 * a3 - (a1 + a2 + a3)) = (a3 - a1) + (a3 - a2) := by omega
  rw [s1, s2, s3]
  have f1 : ((a1 - a2) + (a1 - a3)) * ((a1 - a2) + (a1 - a3))
      = 4 * (a1 * a1) + a2 * a2 + a3 * a3 - 4 * (a1 * a2) - 4 * (a3 * a1) + 2 * (a2 * a3) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul,
        Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
    have c2 : a3 * a2 = a2 * a3 := Int.mul_comm a3 a2
    have c3 : a1 * a3 = a3 * a1 := Int.mul_comm a1 a3
    omega
  have f2 : ((a2 - a1) + (a2 - a3)) * ((a2 - a1) + (a2 - a3))
      = a1 * a1 + 4 * (a2 * a2) + a3 * a3 - 4 * (a1 * a2) - 4 * (a2 * a3) + 2 * (a3 * a1) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul,
        Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
    have c2 : a3 * a2 = a2 * a3 := Int.mul_comm a3 a2
    have c3 : a1 * a3 = a3 * a1 := Int.mul_comm a1 a3
    omega
  have f3 : ((a3 - a1) + (a3 - a2)) * ((a3 - a1) + (a3 - a2))
      = a1 * a1 + a2 * a2 + 4 * (a3 * a3) - 4 * (a3 * a1) - 4 * (a2 * a3) + 2 * (a1 * a2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul,
        Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
    have c2 : a3 * a2 = a2 * a3 := Int.mul_comm a3 a2
    have c3 : a1 * a3 = a3 * a1 := Int.mul_comm a1 a3
    omega
  omega
