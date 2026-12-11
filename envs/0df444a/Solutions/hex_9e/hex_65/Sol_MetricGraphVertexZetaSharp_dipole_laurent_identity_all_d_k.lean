-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.dipole_laurent_identity_all_d_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:27:48.141677+00:00
-- url     : https://prove2.me/submissions/a20800ff-bf28-4cc2-9adc-383fb7428eaa

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d k : Int) :
    d * (d * d * d * (k * k * k) - d * (d * d - 4) * (k * k)
          - (d * d * d - 3 * d * d + 6 * d - 6) * k + d * (d - 1) * (d - 2))
      = (d * d * d * (k * k) - 2 * d * (d - 2) * k - (d - 1) * (d * d - 2)) * (d * k - (d - 2))
        + 2 * (d - 1) * (d - 2) := by
  have lhs_k :
      d * (d * d * d * (k * k * k) - d * (d * d - 4) * (k * k)
            - (d * d * d - 3 * d * d + 6 * d - 6) * k + d * (d - 1) * (d - 2))
      = (d * d * d * d) * (k * k * k)
        - (d * d * (d * d - 4)) * (k * k)
        - (d * (d * d * d - 3 * d * d + 6 * d - 6)) * k
        + d * d * ((d - 1) * (d - 2)) := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
    have c3 : d * (d * d * d * (k * k * k)) = (d * d * d * d) * (k * k * k) := by
      simp only [Int.mul_assoc]
    have c2 : d * (d * (d * d - 4) * (k * k)) = (d * d * (d * d - 4)) * (k * k) := by
      simp only [Int.mul_assoc]
    have c1 : d * ((d * d * d - 3 * d * d + 6 * d - 6) * k)
        = (d * (d * d * d - 3 * d * d + 6 * d - 6)) * k := by
      rw [← Int.mul_assoc]
    have c0 : d * (d * (d - 1) * (d - 2)) = d * d * ((d - 1) * (d - 2)) := by
      simp only [Int.mul_assoc]
    omega
  have rhs_k :
      (d * d * d * (k * k) - 2 * d * (d - 2) * k - (d - 1) * (d * d - 2)) * (d * k - (d - 2))
      = (d * d * d * d) * (k * k * k)
        - (d * d * d * (d - 2) + 2 * d * d * (d - 2)) * (k * k)
        + (2 * d * (d - 2) * (d - 2) - d * ((d - 1) * (d * d - 2))) * k
        + ((d - 1) * (d * d - 2)) * (d - 2) := by
    generalize (d - 1) * (d * d - 2) = P
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have t3 : d * d * d * (k * k) * (d * k) = (d * d * d * d) * (k * k * k) := by
      calc d * d * d * (k * k) * (d * k)
          = d * d * d * ((k * k) * (d * k)) := Int.mul_assoc _ _ _
      _ = d * d * d * (d * (k * k * k)) := by
          rw [Int.mul_left_comm (k * k) d k, Int.mul_assoc k k k]
      _ = (d * d * d * d) * (k * k * k) := by simp only [Int.mul_assoc]
    have t2a : 2 * d * (d - 2) * k * (d * k) = 2 * d * d * (d - 2) * (k * k) := by
      calc 2 * d * (d - 2) * k * (d * k)
          = 2 * d * (d - 2) * (k * (d * k)) := Int.mul_assoc _ _ _
      _ = 2 * d * (d - 2) * (d * (k * k)) := by rw [Int.mul_left_comm k d k]
      _ = 2 * d * ((d - 2) * d) * (k * k) := by simp only [Int.mul_assoc]
      _ = 2 * d * (d * (d - 2)) * (k * k) := by rw [Int.mul_comm (d - 2) d]
      _ = 2 * d * d * (d - 2) * (k * k) := by simp only [Int.mul_assoc]
    have t2b : d * d * d * (k * k) * (d - 2) = d * d * d * (d - 2) * (k * k) := by
      calc d * d * d * (k * k) * (d - 2)
          = d * d * d * ((k * k) * (d - 2)) := Int.mul_assoc _ _ _
      _ = d * d * d * ((d - 2) * (k * k)) := by rw [Int.mul_comm (k * k) (d - 2)]
      _ = d * d * d * (d - 2) * (k * k) := by rw [← Int.mul_assoc]
    have t1a : P * (d * k) = d * P * k := by
      rw [← Int.mul_assoc, Int.mul_comm P d]
    have t1b : 2 * d * (d - 2) * k * (d - 2) = 2 * d * (d - 2) * (d - 2) * k := by
      calc 2 * d * (d - 2) * k * (d - 2)
          = 2 * d * (d - 2) * (k * (d - 2)) := Int.mul_assoc _ _ _
      _ = 2 * d * (d - 2) * ((d - 2) * k) := by rw [Int.mul_comm k (d - 2)]
      _ = 2 * d * (d - 2) * (d - 2) * k := by rw [← Int.mul_assoc]
    have combine2 : d * d * d * (d - 2) * (k * k) + 2 * d * d * (d - 2) * (k * k)
        = (d * d * d * (d - 2) + 2 * d * d * (d - 2)) * (k * k) := by
      rw [Int.add_mul]
    have combine1 : 2 * d * (d - 2) * (d - 2) * k - d * P * k
        = (2 * d * (d - 2) * (d - 2) - d * P) * k := by
      rw [Int.sub_mul]
    omega
  have eq2 : d * d * (d * d - 4) = d * d * d * (d - 2) + 2 * d * d * (d - 2) := by
    have h : d * d - 4 = (d + 2) * (d - 2) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      omega
    rw [h, Int.add_mul, Int.mul_add, ← Int.mul_assoc (d * d) d (d - 2)]
    have h2 : d * d * (2 * (d - 2)) = 2 * d * d * (d - 2) := by
      calc d * d * (2 * (d - 2)) = 2 * (d * d * (d - 2)) := Int.mul_left_comm (d * d) 2 (d - 2)
      _ = 2 * d * d * (d - 2) := by simp only [Int.mul_assoc]
    omega
  have eq1 : d * (d * d * d - 3 * d * d + 6 * d - 6)
      = -(2 * d * (d - 2) * (d - 2) - d * ((d - 1) * (d * d - 2))) := by
    have a : (d - 2) * (d - 2) = d * d - 4 * d + 4 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have b : (d - 1) * (d * d - 2) = d * d * d - d * d - 2 * d + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, ← Int.mul_assoc]; omega
    rw [Int.mul_assoc (2 * d), a, b]
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
    rw [Int.mul_add, Int.mul_sub]
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
    have u1 : 2 * d * (d * d) = 2 * (d * d * d) := by simp only [Int.mul_assoc]
    have u2 : 2 * d * (4 * d) = 8 * (d * d) := by
      calc 2 * d * (4 * d) = 2 * (d * (4 * d)) := Int.mul_assoc _ _ _
      _ = 2 * (4 * (d * d)) := by rw [Int.mul_left_comm d 4 d]
      _ = 8 * (d * d) := by rw [← Int.mul_assoc]; rfl
    have u3 : 2 * d * 4 = 8 * d := by
      calc 2 * d * 4 = 2 * (d * 4) := Int.mul_assoc _ _ _
      _ = 2 * (4 * d) := by rw [Int.mul_comm d 4]
      _ = 8 * d := by rw [← Int.mul_assoc]; rfl
    have v1 : d * (d * d * d) = d * d * d * d := by simp only [Int.mul_assoc]
    have v2 : d * (d * d) = d * d * d := by simp only [Int.mul_assoc]
    have v3 : d * (2 * d) = 2 * (d * d) := Int.mul_left_comm d 2 d
    have v4 : d * (3 * d * d) = 3 * (d * d * d) := by
      calc d * (3 * d * d) = d * (3 * (d * d)) := by rw [Int.mul_assoc 3 d d]
      _ = 3 * (d * (d * d)) := Int.mul_left_comm d 3 (d * d)
      _ = 3 * (d * d * d) := by simp only [Int.mul_assoc]
    have v5 : d * (6 * d) = 6 * (d * d) := Int.mul_left_comm d 6 d
    have v6 : d * 6 = 6 * d := Int.mul_comm d 6
    have v7 : d * 2 = 2 * d := Int.mul_comm d 2
    omega
  have eq0 : d * d * ((d - 1) * (d - 2))
      = ((d - 1) * (d * d - 2)) * (d - 2) + 2 * (d - 1) * (d - 2) := by
    have a : (d - 1) * (d * d - 2) + 2 * (d - 1) = (d - 1) * (d * d) := by
      rw [Int.mul_sub, Int.mul_comm 2 (d - 1)]; omega
    rw [← Int.add_mul, a, Int.mul_comm (d - 1) (d * d), ← Int.mul_assoc]
  rw [lhs_k, rhs_k, eq2, eq1, eq0]
  have hneg : -(2 * d * (d - 2) * (d - 2) - d * ((d - 1) * (d * d - 2))) * k
      = -((2 * d * (d - 2) * (d - 2) - d * ((d - 1) * (d * d - 2))) * k) := Int.neg_mul _ _
  omega
