-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case2_L_le_U
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:37:46.371587+00:00
-- url     : https://prove2.me/submissions/d9a1e896-cb29-415a-9fef-f9f450d5ed79

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K M r : Nat)
    (hM : 2 ≤ M) (hr_lo : 4 ≤ r) (hr_hi : r ≤ 4 * K + 2 * M) (hr_even : r % 2 = 0) :
    case2Lower M r ≤ case2Upper K r := by
  unfold case2Lower case2Upper
  split
  · omega
  · omega
