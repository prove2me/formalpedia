-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case1_sub1b_demands_le_L
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:37:18.212511+00:00
-- url     : https://prove2.me/submissions/f328391b-0d23-4627-8896-6640be5547cc

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (M r1 r2 r3 r4 : Nat)
    (hM : 2 ≤ M) (hr1_lo : 6 ≤ r1) (hr1_hi : r1 ≤ 2 * M)
    (hord12 : r2 ≤ r1) (hord23 : r3 ≤ r2) (hord34 : r4 ≤ r3)
    (hr4_even : r4 % 2 = 0)
    (hsum4 : r1 + r2 + r3 + r4 ≤ 4 * M + 4) :
    (r1 - 4) / 2 ≤ M - 2 ∧ (r2 - 4) / 2 ≤ M - 2 ∧
    (r3 - 4) / 2 ≤ M - 2 ∧ r4 / 2 ≤ M - 2 := by
  exact ⟨by omega, by omega, by omega, by omega⟩
