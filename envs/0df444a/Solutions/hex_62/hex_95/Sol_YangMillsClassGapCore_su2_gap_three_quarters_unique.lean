-- Prove2me | solution 1 for YangMillsClassGapCore.su2_gap_three_quarters_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:34:23.783047+00:00
-- url     : https://prove2.me/submissions/c9fb96dc-3275-4877-bd7d-38a4e269e992

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_f5.hex_ff.Thm_YangMillsClassGapCore_su2Casimir4_strict_mono

open YangMillsClassGapCore

theorem solution (n : Nat) (hn : 1 ≤ n) :
    3 ≤ su2Casimir4 n ∧ (su2Casimir4 n = 3 ↔ n = 1) := by
  constructor
  · by_cases h1 : n = 1
    · subst h1; decide
    · have hgt : 1 < n := by omega
      have hlt := su2Casimir4_strict_mono hgt
      have hval : su2Casimir4 1 = 3 := rfl
      omega
  · constructor
    · intro heq
      by_cases h1 : n = 1
      · exact h1
      · have hgt : 1 < n := by omega
        have hlt := su2Casimir4_strict_mono hgt
        have hval : su2Casimir4 1 = 3 := rfl
        omega
    · intro h1
      subst h1
      rfl
