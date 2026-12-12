-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.second_order_even_correction_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:52:57.625298+00:00
-- url     : https://prove2.me/submissions/9c00ddd2-c83d-429d-94f2-3a40ee8003e9

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution :
    binom 2 1 = 2 ∧
    binom 4 2 = 6 ∧
    (4 * binom 4 1 + binom 4 0) * (3 * 3) = 153 ∧
    64 * 4 * 32 = 8192 ∧
    binom 6 3 = 20 ∧
    36 * binom 6 2 + 9 * binom 6 1 + 4 * binom 6 0 = 598 ∧
    25 * 299 = 7475 ∧
    256 * 18 * 128 = 589824 := by
  decide
