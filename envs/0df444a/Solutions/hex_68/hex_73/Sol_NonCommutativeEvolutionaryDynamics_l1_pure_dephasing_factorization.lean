-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l1_pure_dephasing_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:46:09.467623+00:00
-- url     : https://prove2.me/submissions/5fe4a57c-63af-4364-9c6f-2b6531bc783a

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (s Om gp xi : Int) :
    P1 s Om gp 0 xi = (xi * xi - s * s) * (xi + gp) + 4 * Om * Om * xi := by
  dsimp [P1]
  simp only [Int.add_zero]
  rw [Int.sub_mul]
  omega
