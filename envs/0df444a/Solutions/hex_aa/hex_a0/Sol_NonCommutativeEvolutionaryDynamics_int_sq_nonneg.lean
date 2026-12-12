-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:43:49.167958+00:00
-- url     : https://prove2.me/submissions/a0acd2a8-5663-4410-8a44-ea8cd6385939

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (a : Int) : 0 ≤ a * a :=
  if h : 0 ≤ a then Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -a := by omega
    have hsq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    hsq ▸ Int.mul_nonneg hneg hneg
