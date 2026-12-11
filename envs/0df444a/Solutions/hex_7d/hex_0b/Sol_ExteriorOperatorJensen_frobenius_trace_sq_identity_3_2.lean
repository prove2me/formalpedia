-- Prove2me | solution 2 for ExteriorOperatorJensen.frobenius_trace_sq_identity_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:09:31.985289+00:00
-- url     : https://prove2.me/submissions/535a27c7-bbda-4ccc-812c-fa2a0ade19ec

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (p1 p2 p3 S : Int) (h : p1 + p2 + p3 = S) :
    3 * (3 * (p1 * p1 + p2 * p2 + p3 * p3) - S * S)
    = (3 * p1 - S) * (3 * p1 - S) + (3 * p2 - S) * (3 * p2 - S) + (3 * p3 - S) * (3 * p3 - S) := by
  have e1 : (3 * p1 - S) * (3 * p1 - S) = 9 * (p1 * p1) - 6 * (p1 * S) + S * S := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S (3 * p1)]
    have c1 : 3 * p1 * (3 * p1) = 9 * (p1 * p1) := by
      rw [Int.mul_assoc, ← Int.mul_assoc p1 3 p1, Int.mul_comm p1 3, Int.mul_assoc 3 p1 p1, ← Int.mul_assoc]
      omega
    have c2 : 3 * p1 * S = 3 * (p1 * S) := Int.mul_assoc 3 p1 S
    omega
  have e2 : (3 * p2 - S) * (3 * p2 - S) = 9 * (p2 * p2) - 6 * (p2 * S) + S * S := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S (3 * p2)]
    have c1 : 3 * p2 * (3 * p2) = 9 * (p2 * p2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc p2 3 p2, Int.mul_comm p2 3, Int.mul_assoc 3 p2 p2, ← Int.mul_assoc]
      omega
    have c2 : 3 * p2 * S = 3 * (p2 * S) := Int.mul_assoc 3 p2 S
    omega
  have e3 : (3 * p3 - S) * (3 * p3 - S) = 9 * (p3 * p3) - 6 * (p3 * S) + S * S := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S (3 * p3)]
    have c1 : 3 * p3 * (3 * p3) = 9 * (p3 * p3) := by
      rw [Int.mul_assoc, ← Int.mul_assoc p3 3 p3, Int.mul_comm p3 3, Int.mul_assoc 3 p3 p3, ← Int.mul_assoc]
      omega
    have c2 : 3 * p3 * S = 3 * (p3 * S) := Int.mul_assoc 3 p3 S
    omega
  have hS : p1 * S + p2 * S + p3 * S = S * S := by
    rw [← Int.add_mul, ← Int.add_mul, h]
  omega
