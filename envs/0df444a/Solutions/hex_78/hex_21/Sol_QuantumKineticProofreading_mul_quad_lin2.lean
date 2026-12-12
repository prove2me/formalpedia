-- Prove2me | solution 1 for QuantumKineticProofreading.mul_quad_lin2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:35:01.668262+00:00
-- url     : https://prove2.me/submissions/22159a62-59c7-4e17-96a7-8b90eb0a571a

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (a b c d e p q : Int) :
    (a * (p * p) + b * (p * q) + c * (q * q)) * (d * p + e * q) =
    (a * d) * (p * p * p) + (a * e + b * d) * (p * p * q) +
    (b * e + c * d) * (p * q * q) + (c * e) * (q * q * q) := by
  have h1 : (a * (p * p)) * (d * p) = (a * d) * (p * p * p) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h2 : (a * (p * p)) * (e * q) = (a * e) * (p * p * q) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h3 : (b * (p * q)) * (d * p) = (b * d) * (p * p * q) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm q p]
  have h4 : (b * (p * q)) * (e * q) = (b * e) * (p * q * q) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h5 : (c * (q * q)) * (d * p) = (c * d) * (p * q * q) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm q p]
  have h6 : (c * (q * q)) * (e * q) = (c * e) * (q * q * q) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
      h1, h2, h3, h4, h5, h6, Int.add_mul, Int.add_mul]
  omega
