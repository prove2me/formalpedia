-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.binom_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:49:47.600767+00:00
-- url     : https://prove2.me/submissions/35c7183d-9de7-4a6e-aafc-e7075ae778b6

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_50.hex_16.Thm_NonCommutativeEvolutionaryDynamics_binom_eq_zero_of_lt

open NonCommutativeEvolutionaryDynamics

theorem solution (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      have hs : binom (m + 1) (m + 1) = binom m m + binom m (m + 1) := rfl
      have hz : binom m (m + 1) = 0 := binom_eq_zero_of_lt m (m + 1) (by omega)
      omega
