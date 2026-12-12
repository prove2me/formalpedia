-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.binom_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:49:24.823158+00:00
-- url     : https://prove2.me/submissions/ca3336b3-09e5-4860-a33a-76f8ec32bc52

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      have h : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
      have h0 : binom m 0 = 1 := by cases m <;> rfl
      omega
