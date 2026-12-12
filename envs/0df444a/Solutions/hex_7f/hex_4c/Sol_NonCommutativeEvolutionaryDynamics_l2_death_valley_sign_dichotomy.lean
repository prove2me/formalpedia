-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l2_death_valley_sign_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:48:23.236509+00:00
-- url     : https://prove2.me/submissions/a2639d6b-152f-4891-9ce7-152fda9e8ad7

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_27.hex_b9.Thm_NonCommutativeEvolutionaryDynamics_l2_quadratic_factors_strictly_pos

open NonCommutativeEvolutionaryDynamics

theorem solution (p q : Int) (hq : 0 < q) (hlt : p < q) :
    let num := (q - p) * (4 * p - 3 * q) * (4 * p * p - 3 * p * q + q * q)
    (3 * q < 4 * p → 0 < num) ∧
    (4 * p = 3 * q → num = 0) ∧
    (4 * p < 3 * q → num < 0) := by
  have hquad : 0 < 4 * p * p - 3 * p * q + q * q := (l2_quadratic_factors_strictly_pos p q hq).1
  have hqp : 0 < q - p := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    exact Int.mul_pos (Int.mul_pos hqp (by omega)) hquad
  · intro heq
    have hz : 4 * p - 3 * q = 0 := by omega
    simp [hz]
  · intro hlt3
    have hneg : 0 < -(4 * p - 3 * q) := by omega
    have hpos : 0 < (q - p) * (-(4 * p - 3 * q)) * (4 * p * p - 3 * p * q + q * q) :=
      Int.mul_pos (Int.mul_pos hqp hneg) hquad
    have hrew : (q - p) * (-(4 * p - 3 * q)) * (4 * p * p - 3 * p * q + q * q)
        = -((q - p) * (4 * p - 3 * q) * (4 * p * p - 3 * p * q + q * q)) := by
      rw [Int.mul_neg, Int.neg_mul]
    omega
