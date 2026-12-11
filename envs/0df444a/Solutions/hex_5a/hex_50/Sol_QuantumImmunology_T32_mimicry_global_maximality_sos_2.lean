-- Prove2me | solution 2 for QuantumImmunology.T32_mimicry_global_maximality_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:00:03.67521+00:00
-- url     : https://prove2.me/submissions/a98018ab-4bc0-4780-a215-c3a2c27497fb

import Theorems.hex_d2.hex_f1.Thm_QuantumImmunology_sos_mimicry_aux
import Theorems.hex_2f.hex_62.Thm_QuantumImmunology_sq_sub_eq

open QuantumImmunology

theorem solution (r x S : Int) :
    let num := S * (S + r) - 2 * (r * x)
    let del2 := (S - r) * (S - r) + 4 * (r * (S - x))
    let diff := 2 * (r * x) - r * (S + r)
    num * num - (S * S - r * r) * del2 = diff * diff := by
  dsimp only
  have hnum : S * (S + r) - 2 * (r * x) = (S * S - r * r) - (2 * (r * x) - r * (S + r)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_comm r S]; omega
  have hdel : (S - r) * (S - r) + 4 * (r * (S - x))
      = (S * S - r * r) - 2 * (2 * (r * x) - r * (S + r)) := by
    rw [sq_sub_eq, Int.mul_sub, Int.mul_add, Int.mul_comm r S]; omega
  rw [hnum, hdel]
  exact sos_mimicry_aux (S * S - r * r) (2 * (r * x) - r * (S + r))
