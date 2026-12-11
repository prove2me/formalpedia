-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.catalan_numerator_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:24:45.499074+00:00
-- url     : https://prove2.me/submissions/a1d5e6fc-6e8a-4e08-b690-201c3b81aa19

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d t : Int) :
    (d - 1) * (1 - 2 * t) + d * (d - 2) * (t * (1 - t))
      = (d * t - (d - 1)) * (-(d - 2) * t - 1) := by
  have l1 : (d - 1) * (1 - 2 * t) = d - 1 - 2 * (d * t) + 2 * t := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.one_mul, Int.mul_left_comm d 2 t]
    omega
  have l2 : d * (d - 2) * (t * (1 - t))
      = d * d * t - 2 * (d * t) - (d * d * (t * t) - 2 * (d * (t * t))) := by
    have a : d * (d - 2) = d * d - 2 * d := by rw [Int.mul_sub, Int.mul_comm d 2]
    rw [a, Int.mul_sub, Int.mul_one, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have b1 : 2 * d * t = 2 * (d * t) := Int.mul_assoc 2 d t
    have b2 : 2 * d * (t * t) = 2 * (d * (t * t)) := Int.mul_assoc 2 d (t * t)
    omega
  have r1 : (d * t - (d - 1)) * (-(d - 2) * t - 1)
      = d * t * (-(d - 2) * t) - d * t - (d - 1) * (-(d - 2) * t) + (d - 1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
    omega
  have r2 : d * t * (-(d - 2) * t) = -(d * d * (t * t)) + 2 * (d * (t * t)) := by
    have a : -(d - 2) = 2 - d := by omega
    rw [a, Int.sub_mul, Int.mul_sub]
    have b1 : d * t * (2 * t) = 2 * (d * (t * t)) := by
      calc d * t * (2 * t) = d * (t * (2 * t)) := Int.mul_assoc _ _ _
      _ = d * (2 * (t * t)) := by rw [Int.mul_left_comm t 2 t]
      _ = 2 * (d * (t * t)) := Int.mul_left_comm d 2 (t * t)
    have b2 : d * t * (d * t) = d * d * (t * t) := by
      calc d * t * (d * t) = d * (t * (d * t)) := Int.mul_assoc _ _ _
      _ = d * (d * (t * t)) := by rw [Int.mul_left_comm t d t]
      _ = d * d * (t * t) := by rw [← Int.mul_assoc]
    omega
  have r3 : (d - 1) * (-(d - 2) * t) = -(d * d * t) + 3 * (d * t) - 2 * t := by
    have a : -(d - 2) = 2 - d := by omega
    have c : (2 - d) * t = 2 * t - d * t := Int.sub_mul 2 d t
    rw [a, c, Int.sub_mul, Int.mul_sub, Int.one_mul]
    have b1 : d * (2 * t) = 2 * (d * t) := Int.mul_left_comm d 2 t
    have b2 : d * (d * t) = d * d * t := by rw [← Int.mul_assoc]
    omega
  omega
