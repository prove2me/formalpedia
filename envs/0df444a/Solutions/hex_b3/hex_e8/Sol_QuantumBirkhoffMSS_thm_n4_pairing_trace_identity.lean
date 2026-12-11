-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_n4_pairing_trace_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:40:57.178817+00:00
-- url     : https://prove2.me/submissions/edab4e3f-abb5-4bfe-b5ad-af8983143b29

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (v1 v2 v3 v4 p12 p13 p14 p23 p24 p34 : Int)
    (h12 : 2 * (p12 - p34) = v3 + v4 - v1 - v2)
    (h13 : 2 * (p13 - p24) = v2 + v4 - v1 - v3)
    (h14 : 2 * (p14 - p23) = v2 + v3 - v1 - v4) :
    8 * (p12 * p34 + p13 * p24 + p14 * p23) =
    4 * (p12 * p12 + p13 * p13 + p14 * p14 + p23 * p23 + p24 * p24 + p34 * p34) -
    4 * (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4) +
    (v1 + v2 + v3 + v4) * (v1 + v2 + v3 + v4) := by
  have sq_diff : ∀ a b : Int, 8 * (a * b) = 4 * (a * a + b * b) - (2 * (a - b)) * (2 * (a - b)) := by
    intro a b
    have t1 : (2 * (a - b)) * (2 * (a - b)) = 4 * ((a - b) * (a - b)) := by
      generalize hd : (a - b) = d
      rw [Int.mul_assoc 2 d (2 * d), Int.mul_comm d (2 * d), Int.mul_assoc 2 d d,
          ← Int.mul_assoc 2 2 (d * d)]; rfl
    have t2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    rw [t1, t2]; omega
  have e1 := sq_diff p12 p34
  have e2 := sq_diff p13 p24
  have e3 := sq_diff p14 p23
  rw [h12] at e1; rw [h13] at e2; rw [h14] at e3
  have hv_pair : ∀ x y : Int, (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x + y * y) := by
    intro x y
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm y x]; omega
  have h1 := hv_pair (v1 + v2) (v3 + v4)
  have h2 := hv_pair (v1 - v2) (v3 - v4)
  have h3 := hv_pair v1 v2
  have h4 := hv_pair v3 v4
  have r1 : v3 + v4 - v1 - v2 = -((v1 + v2) - (v3 + v4)) := by omega
  have r2 : v2 + v4 - v1 - v3 = -((v1 - v2) + (v3 - v4)) := by omega
  have r3 : v2 + v3 - v1 - v4 = -((v1 - v2) - (v3 - v4)) := by omega
  have r4 : v1 + v2 + v3 + v4 = (v1 + v2) + (v3 + v4) := by omega
  rw [r1] at e1; rw [r2] at e2; rw [r3] at e3; rw [r4]
  rw [Int.neg_mul_neg] at e1; rw [Int.neg_mul_neg] at e2; rw [Int.neg_mul_neg] at e3
  omega
