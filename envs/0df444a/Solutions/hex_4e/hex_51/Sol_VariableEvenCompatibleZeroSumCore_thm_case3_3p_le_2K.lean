-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_3p_le_2K
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:39:17.324848+00:00
-- url     : https://prove2.me/submissions/d029bdc2-3ed4-4aad-a4f0-78c465d6d81c

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K p : Nat) (hsum : 12 * p ≤ 8 * K) : 3 * p ≤ 2 * K := by
  omega
