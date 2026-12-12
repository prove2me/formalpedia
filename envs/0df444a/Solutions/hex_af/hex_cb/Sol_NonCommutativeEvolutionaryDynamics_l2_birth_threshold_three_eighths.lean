-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l2_birth_threshold_three_eighths
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:48:39.8163+00:00
-- url     : https://prove2.me/submissions/3f79cdb7-d49c-4b04-8e06-34e779523383

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution :
    (3 * 3 * (4 - 3)) * (8 * 8) = (3 * 3) * (4 * 4 * (4 * 3 - 2 * 4)) := by
  decide
