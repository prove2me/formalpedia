-- Prove2me | solution 1 for cert246Data.left_locations_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:58:51.345176+00:00
-- url     : https://prove2.me/submissions/afacd9d2-1659-4485-b406-0759cfc1ce18

import Definitions.hex_60.hex_6c.Def_PG246_LeftSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
private theorem check0 : CertLhsLocationBlockCorrect 0 := by exact Eq.refl true
private theorem check1 : CertLhsLocationBlockCorrect 1 := by exact Eq.refl true
private theorem check2 : CertLhsLocationBlockCorrect 2 := by exact Eq.refl true
private theorem check3 : CertLhsLocationBlockCorrect 3 := by exact Eq.refl true
private theorem check4 : CertLhsLocationBlockCorrect 4 := by exact Eq.refl true
private theorem check5 : CertLhsLocationBlockCorrect 5 := by exact Eq.refl true
private theorem check6 : CertLhsLocationBlockCorrect 6 := by exact Eq.refl true
private theorem check7 : CertLhsLocationBlockCorrect 7 := by exact Eq.refl true
private theorem check8 : CertLhsLocationBlockCorrect 8 := by exact Eq.refl true
private theorem check9 : CertLhsLocationBlockCorrect 9 := by exact Eq.refl true
private theorem check10 : CertLhsLocationBlockCorrect 10 := by exact Eq.refl true
private theorem check11 : CertLhsLocationBlockCorrect 11 := by exact Eq.refl true
private theorem check12 : CertLhsLocationBlockCorrect 12 := by exact Eq.refl true
private theorem check13 : CertLhsLocationBlockCorrect 13 := by exact Eq.refl true
private theorem check14 : CertLhsLocationBlockCorrect 14 := by exact Eq.refl true
private theorem check15 : CertLhsLocationBlockCorrect 15 := by exact Eq.refl true
private theorem check16 : CertLhsLocationBlockCorrect 16 := by exact Eq.refl true
private theorem check17 : CertLhsLocationBlockCorrect 17 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 18) : CertLhsLocationBlockCorrect i := by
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
