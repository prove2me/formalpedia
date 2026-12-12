-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.binom_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:49:36.187029+00:00
-- url     : https://prove2.me/submissions/d413232d-7194-4431-8e74-d714699fb349

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution : ∀ a b : Nat, a < b → binom a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
      have h1 : binom a b = 0 := solution a b (by omega)
      have h2 : binom a (b + 1) = 0 := solution a (b + 1) (by omega)
      have hs : binom (a + 1) (b + 1) = binom a b + binom a (b + 1) := rfl
      omega
