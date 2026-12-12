-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l1_zeno_root_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:46:26.09552+00:00
-- url     : https://prove2.me/submissions/1532ba23-b4dd-484c-b615-bd7d4112e78d

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (s Om gp : Int) (hs : 0 < s) (hOm : 0 < Om) (hgp : 0 < gp) :
    P1 s Om gp 0 0 < 0 ∧ 0 < P1 s Om gp 0 s := by
  constructor
  · dsimp [P1]
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
    have hpos : 0 < s * s * gp := Int.mul_pos (Int.mul_pos hs hs) hgp
    omega
  · dsimp [P1]
    simp only [Int.add_zero]
    have h4 : 0 < 4 * Om * Om * s := by
      have h4o : 0 < 4 * (Om * Om) := Int.mul_pos (by omega) (Int.mul_pos hOm hOm)
      have h4os : 0 < 4 * (Om * Om) * s := Int.mul_pos h4o hs
      simpa only [Int.mul_assoc] using h4os
    omega
