-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.catalan_central_binomial_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:50:43.663386+00:00
-- url     : https://prove2.me/submissions/9c8d6bd5-9a3c-441a-9011-2bddf232b1f6

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_29.hex_5f.Thm_NonCommutativeEvolutionaryDynamics_binom_absorption
import Theorems.hex_eb.hex_ad.Thm_NonCommutativeEvolutionaryDynamics_binom_symm

open NonCommutativeEvolutionaryDynamics

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (m + 1) * binom (2 * m) (m - 1) = m * binom (2 * m) m := by
  cases m with
  | zero => omega
  | succ k =>
      have h1 : (k + 1) * binom (2 * k + 2) (k + 1) = (2 * k + 2) * binom (2 * k + 1) k :=
        binom_absorption (2 * k + 1) k
      have h2 : (k + 2) * binom (2 * k + 2) (k + 2) = (2 * k + 2) * binom (2 * k + 1) (k + 1) :=
        binom_absorption (2 * k + 1) (k + 1)
      have hsym1 := binom_symm (2 * k + 1) k (by omega)
      have hsub1 : 2 * k + 1 - k = k + 1 := by omega
      rw [hsub1] at hsym1
      have hsym2 := binom_symm (2 * k + 2) k (by omega)
      have hsub2 : 2 * k + 2 - k = k + 2 := by omega
      rw [hsub2] at hsym2
      have h2m : 2 * (k + 1) = 2 * k + 2 := by omega
      have hsub3 : (k + 1) - 1 = k := by omega
      rw [h2m, hsub3, hsym2]
      rw [← hsym1] at h2
      have hEq : (k + 2) * binom (2 * k + 2) (k + 2) = (k + 1) * binom (2 * k + 2) (k + 1) := by
        rw [h2, ← h1]
      exact hEq
