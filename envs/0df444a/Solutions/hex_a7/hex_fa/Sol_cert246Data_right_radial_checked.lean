-- Prove2me | solution 1 for cert246Data.right_radial_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:24:53.82306+00:00
-- url     : https://prove2.me/submissions/3b9eb1b8-a294-4fe6-815b-7a41ab35daa9

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000
set_option maxHeartbeats 6000000
private theorem check0 : CertRhsRadialBlockCorrect 0 := by exact Eq.refl true
private theorem check1 : CertRhsRadialBlockCorrect 1 := by exact Eq.refl true
private theorem check2 : CertRhsRadialBlockCorrect 2 := by exact Eq.refl true
private theorem check3 : CertRhsRadialBlockCorrect 3 := by exact Eq.refl true
private theorem check4 : CertRhsRadialBlockCorrect 4 := by exact Eq.refl true
private theorem check5 : CertRhsRadialBlockCorrect 5 := by exact Eq.refl true
private theorem check6 : CertRhsRadialBlockCorrect 6 := by exact Eq.refl true
private theorem check7 : CertRhsRadialBlockCorrect 7 := by exact Eq.refl true
private theorem check8 : CertRhsRadialBlockCorrect 8 := by exact Eq.refl true
private theorem check9 : CertRhsRadialBlockCorrect 9 := by exact Eq.refl true
private theorem check10 : CertRhsRadialBlockCorrect 10 := by exact Eq.refl true
private theorem check11 : CertRhsRadialBlockCorrect 11 := by exact Eq.refl true
private theorem check12 : CertRhsRadialBlockCorrect 12 := by exact Eq.refl true
private theorem check13 : CertRhsRadialBlockCorrect 13 := by exact Eq.refl true
private theorem check14 : CertRhsRadialBlockCorrect 14 := by exact Eq.refl true
private theorem check15 : CertRhsRadialBlockCorrect 15 := by exact Eq.refl true
private theorem check16 : CertRhsRadialBlockCorrect 16 := by exact Eq.refl true
private theorem check17 : CertRhsRadialBlockCorrect 17 := by exact Eq.refl true
private theorem check18 : CertRhsRadialBlockCorrect 18 := by exact Eq.refl true
private theorem check19 : CertRhsRadialBlockCorrect 19 := by exact Eq.refl true
private theorem check20 : CertRhsRadialBlockCorrect 20 := by exact Eq.refl true
private theorem check21 : CertRhsRadialBlockCorrect 21 := by exact Eq.refl true
private theorem check22 : CertRhsRadialBlockCorrect 22 := by exact Eq.refl true
private theorem check23 : CertRhsRadialBlockCorrect 23 := by exact Eq.refl true
private theorem check24 : CertRhsRadialBlockCorrect 24 := by exact Eq.refl true
private theorem check25 : CertRhsRadialBlockCorrect 25 := by exact Eq.refl true
private theorem check26 : CertRhsRadialBlockCorrect 26 := by exact Eq.refl true
private theorem check27 : CertRhsRadialBlockCorrect 27 := by exact Eq.refl true
private theorem check28 : CertRhsRadialBlockCorrect 28 := by exact Eq.refl true
private theorem check29 : CertRhsRadialBlockCorrect 29 := by exact Eq.refl true
private theorem check30 : CertRhsRadialBlockCorrect 30 := by exact Eq.refl true
private theorem check31 : CertRhsRadialBlockCorrect 31 := by exact Eq.refl true
private theorem check32 : CertRhsRadialBlockCorrect 32 := by exact Eq.refl true
private theorem check33 : CertRhsRadialBlockCorrect 33 := by exact Eq.refl true
private theorem check34 : CertRhsRadialBlockCorrect 34 := by exact Eq.refl true
private theorem check35 : CertRhsRadialBlockCorrect 35 := by exact Eq.refl true
private theorem check36 : CertRhsRadialBlockCorrect 36 := by exact Eq.refl true
private theorem check37 : CertRhsRadialBlockCorrect 37 := by exact Eq.refl true
private theorem check38 : CertRhsRadialBlockCorrect 38 := by exact Eq.refl true
private theorem check39 : CertRhsRadialBlockCorrect 39 := by exact Eq.refl true
private theorem check40 : CertRhsRadialBlockCorrect 40 := by exact Eq.refl true
private theorem check41 : CertRhsRadialBlockCorrect 41 := by exact Eq.refl true
private theorem check42 : CertRhsRadialBlockCorrect 42 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 43) : CertRhsRadialBlockCorrect i := by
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
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
