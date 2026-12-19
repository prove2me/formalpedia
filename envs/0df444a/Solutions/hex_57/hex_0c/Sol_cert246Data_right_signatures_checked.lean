-- Prove2me | solution 1 for cert246Data.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:24:53.833839+00:00
-- url     : https://prove2.me/submissions/b5d8bf7d-677f-49f7-a20d-21e603d0c973

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000
set_option maxHeartbeats 6000000
private theorem check0 : CertRhsFeatureSignatureBlockCorrect 0 := by exact Eq.refl true
private theorem check1 : CertRhsFeatureSignatureBlockCorrect 1 := by exact Eq.refl true
private theorem check2 : CertRhsFeatureSignatureBlockCorrect 2 := by exact Eq.refl true
private theorem check3 : CertRhsFeatureSignatureBlockCorrect 3 := by exact Eq.refl true
private theorem check4 : CertRhsFeatureSignatureBlockCorrect 4 := by exact Eq.refl true
private theorem check5 : CertRhsFeatureSignatureBlockCorrect 5 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 6) : CertRhsFeatureSignatureBlockCorrect i := by
  interval_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
