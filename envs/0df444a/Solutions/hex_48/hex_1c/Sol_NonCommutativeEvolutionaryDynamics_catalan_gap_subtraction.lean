-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.catalan_gap_subtraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:51:00.283725+00:00
-- url     : https://prove2.me/submissions/14675801-dd39-4aac-8f71-cca008eaeb75

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_52.hex_aa.Thm_NonCommutativeEvolutionaryDynamics_catalan_central_binomial_gap_identity

open NonCommutativeEvolutionaryDynamics

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (m + 1) * (binom (2 * m) m - binom (2 * m) (m - 1)) = binom (2 * m) m := by
  have h := catalan_central_binomial_gap_identity m hm
  have hle : binom (2 * m) (m - 1) ≤ binom (2 * m) m :=
    if hgt : binom (2 * m) m < binom (2 * m) (m - 1) then by
      have h1 : (m + 1) * binom (2 * m) m < (m + 1) * binom (2 * m) (m - 1) :=
        Nat.mul_lt_mul_of_pos_left hgt (by omega)
      have h2 : m * binom (2 * m) m ≤ (m + 1) * binom (2 * m) m :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    else by omega
  rw [Nat.mul_sub, h]
  have hlin : (m + 1) * binom (2 * m) m = m * binom (2 * m) m + binom (2 * m) m := by
    rw [Nat.add_mul, Nat.one_mul]
  omega
