-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.catalan_gf_master_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:25:02.096691+00:00
-- url     : https://prove2.me/submissions/2b3c0c53-ac57-43a6-bcbf-75ce396ad019

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d t : Int) :
    2 * (1 + (d - 2) * t) * (1 - 2 * t) - d * (1 - d * t)
      - (2 - d) * ((1 - d * t) * ((1 - 2 * t) * (1 - 2 * t)))
      = 4 * d * (d - 2) * (t * t * (1 - t)) := by
  have p1 : 2 * (1 + (d - 2) * t) * (1 - 2 * t)
      = 2 + 2 * (d * t) - 8 * t - 4 * (d * (t * t)) + 8 * (t * t) := by
    have a : (1 + (d - 2) * t) * (1 - 2 * t)
        = 1 + (d - 2) * t - 2 * t - 2 * ((d - 2) * (t * t)) := by
      rw [Int.mul_sub, Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_one]
      have b : (d - 2) * t * (2 * t) = 2 * ((d - 2) * (t * t)) := by
        calc (d - 2) * t * (2 * t) = (d - 2) * (t * (2 * t)) := Int.mul_assoc _ _ _
        _ = (d - 2) * (2 * (t * t)) := by rw [Int.mul_left_comm t 2 t]
        _ = 2 * ((d - 2) * (t * t)) := Int.mul_left_comm (d - 2) 2 (t * t)
      omega
    have c1 : (d - 2) * t = d * t - 2 * t := Int.sub_mul d 2 t
    have c2 : (d - 2) * (t * t) = d * (t * t) - 2 * (t * t) := Int.sub_mul d 2 (t * t)
    rw [Int.mul_assoc, a, c1, c2]
    omega
  have p2 : d * (1 - d * t) = d - d * d * t := by
    rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc]
  have sq : (1 - 2 * t) * (1 - 2 * t) = 1 - 4 * t + 4 * (t * t) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    have b : 2 * t * (2 * t) = 4 * (t * t) := by
      calc 2 * t * (2 * t) = 2 * (t * (2 * t)) := Int.mul_assoc _ _ _
      _ = 2 * (2 * (t * t)) := by rw [Int.mul_left_comm t 2 t]
      _ = 4 * (t * t) := by rw [← Int.mul_assoc]; rfl
    omega
  have p3 : (1 - d * t) * ((1 - 2 * t) * (1 - 2 * t))
      = 1 - 4 * t + 4 * (t * t) - d * t + 4 * (d * (t * t)) - 4 * (d * (t * t * t)) := by
    rw [sq, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_sub, Int.mul_one]
    have b1 : d * t * (4 * t) = 4 * (d * (t * t)) := by
      calc d * t * (4 * t) = d * (t * (4 * t)) := Int.mul_assoc _ _ _
      _ = d * (4 * (t * t)) := by rw [Int.mul_left_comm t 4 t]
      _ = 4 * (d * (t * t)) := Int.mul_left_comm d 4 (t * t)
    have b2 : d * t * (4 * (t * t)) = 4 * (d * (t * t * t)) := by
      calc d * t * (4 * (t * t)) = d * (t * (4 * (t * t))) := Int.mul_assoc _ _ _
      _ = d * (4 * (t * (t * t))) := by rw [Int.mul_left_comm t 4 (t * t)]
      _ = 4 * (d * (t * (t * t))) := Int.mul_left_comm d 4 (t * (t * t))
      _ = 4 * (d * (t * t * t)) := by rw [Int.mul_assoc t t t]
    omega
  have p4 : (2 - d) * ((1 - d * t) * ((1 - 2 * t) * (1 - 2 * t)))
      = 2 - 8 * t + 8 * (t * t) - 2 * (d * t) + 8 * (d * (t * t)) - 8 * (d * (t * t * t))
        - (d - 4 * (d * t) + 4 * (d * (t * t)) - d * d * t + 4 * (d * d * (t * t)) - 4 * (d * d * (t * t * t))) := by
    rw [p3, Int.sub_mul]
    have q1 : 2 * (1 - 4 * t + 4 * (t * t) - d * t + 4 * (d * (t * t)) - 4 * (d * (t * t * t)))
        = 2 - 8 * t + 8 * (t * t) - 2 * (d * t) + 8 * (d * (t * t)) - 8 * (d * (t * t * t)) := by
      omega
    have q2 : d * (1 - 4 * t + 4 * (t * t) - d * t + 4 * (d * (t * t)) - 4 * (d * (t * t * t)))
        = d - 4 * (d * t) + 4 * (d * (t * t)) - d * d * t + 4 * (d * d * (t * t)) - 4 * (d * d * (t * t * t)) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_one]
      have s1 : d * (4 * t) = 4 * (d * t) := Int.mul_left_comm d 4 t
      have s2 : d * (4 * (t * t)) = 4 * (d * (t * t)) := Int.mul_left_comm d 4 (t * t)
      have s3 : d * (d * t) = d * d * t := by rw [← Int.mul_assoc]
      have s4 : d * (4 * (d * (t * t))) = 4 * (d * d * (t * t)) := by
        calc d * (4 * (d * (t * t))) = 4 * (d * (d * (t * t))) := Int.mul_left_comm d 4 _
        _ = 4 * (d * d * (t * t)) := by rw [← Int.mul_assoc d d (t * t)]
      have s5 : d * (4 * (d * (t * t * t))) = 4 * (d * d * (t * t * t)) := by
        calc d * (4 * (d * (t * t * t))) = 4 * (d * (d * (t * t * t))) := Int.mul_left_comm d 4 _
        _ = 4 * (d * d * (t * t * t)) := by rw [← Int.mul_assoc d d (t * t * t)]
      omega
    omega
  have rhs : 4 * d * (d - 2) * (t * t * (1 - t))
      = 4 * (d * d * (t * t)) - 4 * (d * d * (t * t * t)) - 8 * (d * (t * t)) + 8 * (d * (t * t * t)) := by
    have a : 4 * d * (d - 2) = 4 * (d * d) - 8 * d := by
      rw [Int.mul_sub, Int.mul_assoc 4 d d]
      have b : 4 * d * 2 = 8 * d := by
        calc 4 * d * 2 = 4 * (d * 2) := Int.mul_assoc 4 d 2
        _ = 4 * (2 * d) := by rw [Int.mul_comm d 2]
        _ = 8 * d := by rw [← Int.mul_assoc]; rfl
      omega
    rw [a, Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have b1 : 4 * (d * d) * (t * t) = 4 * (d * d * (t * t)) := Int.mul_assoc 4 (d * d) (t * t)
    have b2 : 4 * (d * d) * (t * t * t) = 4 * (d * d * (t * t * t)) := Int.mul_assoc 4 (d * d) (t * t * t)
    have b3 : 8 * d * (t * t) = 8 * (d * (t * t)) := Int.mul_assoc 8 d (t * t)
    have b4 : 8 * d * (t * t * t) = 8 * (d * (t * t * t)) := Int.mul_assoc 8 d (t * t * t)
    omega
  omega
