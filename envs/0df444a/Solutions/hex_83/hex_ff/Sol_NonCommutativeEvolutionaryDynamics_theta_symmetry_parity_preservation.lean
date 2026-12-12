-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.theta_symmetry_parity_preservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:52:12.859673+00:00
-- url     : https://prove2.me/submissions/316a543d-df2e-43ee-a018-254734a688e4

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (nx r t : Int)
    (hnx : nx % 2 = 0) (hrt : (r - t) % 2 = 0) :
    (nx - r + t) % 2 = 0 := by
  omega
