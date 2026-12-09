-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case2_good_orbits_in_2Q
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:39:00.592152+00:00
-- url     : https://prove2.me/submissions/bab12612-ef5c-4f4d-8020-be9241f6b941

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K M : Nat)
    (hK : 1 ≤ K) (hM : 8 * K * K - 2 * K ≤ M) :
    K + 1 ≤ (M - 2 * K) / 2 := by
  have hK2 : K ≤ K * K := Nat.le_mul_self K
  have h8 : 8 * K * K = 8 * (K * K) := Nat.mul_assoc 8 K K
  omega
