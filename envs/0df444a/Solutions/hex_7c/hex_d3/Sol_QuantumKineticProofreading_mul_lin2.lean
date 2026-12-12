-- Prove2me | solution 1 for QuantumKineticProofreading.mul_lin2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:34:50.02893+00:00
-- url     : https://prove2.me/submissions/f12a462f-c0a9-45e2-85f0-0dc51d6583c8

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (a b c d p q : Int) :
    (a * p + b * q) * (c * p + d * q) =
    (a * c) * (p * p) + (a * d + b * c) * (p * q) + (b * d) * (q * q) := by
  have h1 : (a * p) * (c * p) = (a * c) * (p * p) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h2 : (a * p) * (d * q) = (a * d) * (p * q) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h3 : (b * q) * (c * p) = (b * c) * (p * q) := by
    rw [Int.mul_comm (b * q) (c * p)]
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h4 : (b * q) * (d * q) = (b * d) * (q * q) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3, h4, Int.add_mul]
  omega
