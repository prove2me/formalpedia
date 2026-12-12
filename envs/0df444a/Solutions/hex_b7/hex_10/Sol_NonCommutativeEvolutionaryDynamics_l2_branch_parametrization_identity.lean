-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l2_branch_parametrization_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:47:32.93827+00:00
-- url     : https://prove2.me/submissions/6f92a108-5bed-4bc5-8790-abeed3974b55

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (p q : Int) :
    2 * (2 * p - q) * (p * p * p - p * p * q)
    + 4 * (p * p * (q - p)) * p
    - 2 * q * (p * p * (q - p)) = 0 := by
  have h1 : p * p * p - p * p * q = -(p * p * (q - p)) := by
    rw [Int.mul_sub]; omega
  have h2 : 4 * (p * p * (q - p)) * p = (4 * p) * (p * p * (q - p)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have h3 : 2 * (2 * p - q) = 4 * p - 2 * q := by
    rw [Int.mul_sub]; omega
  rw [h1, h2, h3, Int.mul_neg, Int.sub_mul]
  have h4 : (4 * p) * (p * p * (q - p)) - (2 * q) * (p * p * (q - p))
      = (4 * p - 2 * q) * (p * p * (q - p)) := by rw [Int.sub_mul]
  have h5 : (4 * p) * (p * p * (q - p)) - 2 * q * (p * p * (q - p))
      = (4 * p - 2 * q) * (p * p * (q - p)) := h4
  have h6 : -(4 * p * (p * p * (q - p)) - 2 * q * (p * p * (q - p)))
      + 4 * p * (p * p * (q - p)) - 2 * q * (p * p * (q - p)) = 0 := by omega
  exact h6
