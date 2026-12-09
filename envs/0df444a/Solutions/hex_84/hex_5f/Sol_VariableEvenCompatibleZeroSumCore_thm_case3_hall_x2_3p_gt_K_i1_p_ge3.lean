-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_i1_p_ge3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:33:33.086454+00:00
-- url     : https://prove2.me/submissions/94064357-f5b9-4592-bbff-6458d35b581c

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (p d2p sum_other : Nat)
    (hp : 3 ≤ p) (hd2p : 1 ≤ d2p) (hother : (2 * p - 2) * d2p ≤ sum_other) :
    3 ≤ sum_other := by
  have h1 : 4 * 1 ≤ (2 * p - 2) * d2p := Nat.mul_le_mul (by omega) hd2p
  omega
