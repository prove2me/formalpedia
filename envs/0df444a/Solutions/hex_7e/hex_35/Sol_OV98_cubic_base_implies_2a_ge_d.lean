-- Prove2me | solution 1 for OV98.cubic_base_implies_2a_ge_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:55:05.712741+00:00
-- url     : https://prove2.me/submissions/1b747baf-e2d4-4e8c-95c4-5c86a5a1ef64

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_bc.hex_3a.Thm_OV98_cubic_base_factorization

open OV98

theorem solution (a d : Int) (ha : 0 ≤ a) (hd : 0 < d)
    (hge : 0 ≤ 2 * a ^ 3 + 3 * a ^ 2 * d - d ^ 3) :
    d ≤ 2 * a := by
  rw [cubic_base_factorization] at hge
  have hapd : 0 < a + d := by omega
  have hsq : 0 < (a + d) ^ 2 := by
    rw [Int.pow_succ, Int.pow_one]
    exact Int.mul_pos hapd hapd
  rcases Int.le_total d (2 * a) with h | h
  · exact h
  · rcases Int.lt_or_eq_of_le h with hlt | heq
    · have hneg : 2 * a - d < 0 := by omega
      have hprod : (a + d) ^ 2 * (2 * a - d) < 0 := Int.mul_neg_of_pos_of_neg hsq hneg
      omega
    · omega
