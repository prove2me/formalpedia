-- Prove2me | solution 1 for YangMillsClassGapCore.so3_gap_two_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:34:40.724321+00:00
-- url     : https://prove2.me/submissions/c222269d-9430-4dd8-94da-e112e405064d

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_f5.hex_ff.Thm_YangMillsClassGapCore_su2Casimir4_strict_mono

open YangMillsClassGapCore

theorem solution (m : Nat) (hm : 1 ≤ m) :
    8 ≤ su2Casimir4 (2 * m) ∧ (su2Casimir4 (2 * m) = 8 ↔ m = 1) := by
  constructor
  · by_cases h1 : m = 1
    · subst h1; decide
    · have hgt : 2 < 2 * m := by omega
      have hlt := su2Casimir4_strict_mono hgt
      have hval : su2Casimir4 2 = 8 := rfl
      omega
  · constructor
    · intro heq
      by_cases h1 : m = 1
      · exact h1
      · have hgt : 2 < 2 * m := by omega
        have hlt := su2Casimir4_strict_mono hgt
        have hval : su2Casimir4 2 = 8 := rfl
        omega
    · intro h1
      subst h1
      rfl
