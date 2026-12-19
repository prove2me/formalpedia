-- Prove2me | solution 1 for cert246Data.right_keys_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:25:33.557323+00:00
-- url     : https://prove2.me/submissions/b1c59669-f55a-4d02-ab83-0b62fa0a9e99

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000
set_option maxHeartbeats 6000000
private theorem check0 : CertRhsKeysBlockCorrect 0 := by exact Eq.refl true
private theorem check1 : CertRhsKeysBlockCorrect 1 := by exact Eq.refl true
private theorem check2 : CertRhsKeysBlockCorrect 2 := by exact Eq.refl true
private theorem check3 : CertRhsKeysBlockCorrect 3 := by exact Eq.refl true
private theorem check4 : CertRhsKeysBlockCorrect 4 := by exact Eq.refl true
private theorem check5 : CertRhsKeysBlockCorrect 5 := by exact Eq.refl true
private theorem check6 : CertRhsKeysBlockCorrect 6 := by exact Eq.refl true
private theorem check7 : CertRhsKeysBlockCorrect 7 := by exact Eq.refl true
private theorem check8 : CertRhsKeysBlockCorrect 8 := by exact Eq.refl true
private theorem check9 : CertRhsKeysBlockCorrect 9 := by exact Eq.refl true
private theorem check10 : CertRhsKeysBlockCorrect 10 := by exact Eq.refl true
private theorem check11 : CertRhsKeysBlockCorrect 11 := by exact Eq.refl true
private theorem check12 : CertRhsKeysBlockCorrect 12 := by exact Eq.refl true
private theorem check13 : CertRhsKeysBlockCorrect 13 := by exact Eq.refl true
private theorem check14 : CertRhsKeysBlockCorrect 14 := by exact Eq.refl true
private theorem check15 : CertRhsKeysBlockCorrect 15 := by exact Eq.refl true
private theorem check16 : CertRhsKeysBlockCorrect 16 := by exact Eq.refl true
private theorem check17 : CertRhsKeysBlockCorrect 17 := by exact Eq.refl true
private theorem check18 : CertRhsKeysBlockCorrect 18 := by exact Eq.refl true
private theorem check19 : CertRhsKeysBlockCorrect 19 := by exact Eq.refl true
private theorem check20 : CertRhsKeysBlockCorrect 20 := by exact Eq.refl true
private theorem check21 : CertRhsKeysBlockCorrect 21 := by exact Eq.refl true
private theorem check22 : CertRhsKeysBlockCorrect 22 := by exact Eq.refl true
private theorem check23 : CertRhsKeysBlockCorrect 23 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 24) : CertRhsKeysBlockCorrect i := by
  interval_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
