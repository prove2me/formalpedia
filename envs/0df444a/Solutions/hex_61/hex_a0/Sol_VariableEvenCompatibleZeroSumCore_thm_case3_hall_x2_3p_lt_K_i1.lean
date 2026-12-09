-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_lt_K_i1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:41:12.56408+00:00
-- url     : https://prove2.me/submissions/06484cb7-4ba1-466e-bda2-45722ba82c08

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K p d1 d2p sum_other : Nat)
    (hp : 2 ≤ p) (h3p : 3 * p ≤ K - 1) (hd1 : d1 ≤ K - 3)
    (htot : d1 + d2p + sum_other = 2 * K - 3 * p)
    (hother : (2 * p - 2) * d2p ≤ sum_other) :
    3 ≤ sum_other := by
  have h2p : 2 * d2p ≤ (2 * p - 2) * d2p := Nat.mul_le_mul_right d2p (by omega)
  omega
