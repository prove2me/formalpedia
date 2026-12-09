-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case2_M_ge_2K
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:37:34.827708+00:00
-- url     : https://prove2.me/submissions/3d3d748d-7497-455d-9b53-7f2c94c5d304

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K M n : Nat)
    (hK : 1 ≤ K) (hn : 4 * K + 2 * M = n) (hidx : 8 * K ≤ n) :
    2 * K ≤ M ∧ 2 ≤ M := by
  exact ⟨by omega, by omega⟩
