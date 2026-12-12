-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.quantum_darwinian_variance_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:45:07.456263+00:00
-- url     : https://prove2.me/submissions/a77e22f2-bbf5-4116-acae-1da52ce0f8a7

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (varF varH comm : Int)
    (hvarF : 0 < varF)
    (hstat : 2 * varF = comm)
    (hrob : comm * comm ≤ 4 * varF * varH) :
    varF ≤ varH := by
  have hsq : comm * comm = 4 * varF * varF := by
    rw [← hstat]
    have hn : (2 : Int) * 2 = 4 := by decide
    calc
      (2 * varF) * (2 * varF) = (2 * 2) * (varF * varF) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 4 * varF * varF := by rw [hn]; simp only [Int.mul_assoc]
  have h1 : 4 * varF * varF ≤ 4 * varF * varH := by omega
  have hdiff : 0 ≤ 4 * varF * (varH - varF) := by
    rw [Int.mul_sub]; omega
  exact if hle : varF ≤ varH then hle
  else by
    have hpos : 0 < 4 * varF * (varF - varH) := Int.mul_pos (by omega) (by omega)
    have hneg_eq : 4 * varF * (varH - varF) = -(4 * varF * (varF - varH)) := by
      rw [← Int.mul_neg]; congr 1; omega
    omega
