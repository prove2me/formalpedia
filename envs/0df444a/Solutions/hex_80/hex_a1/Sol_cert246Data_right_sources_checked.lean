-- Prove2me | solution 1 for cert246Data.right_sources_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:24:53.918195+00:00
-- url     : https://prove2.me/submissions/bc72c0bb-d666-461f-94ce-669ca64445bc

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000
set_option maxHeartbeats 6000000
private theorem check0 : CertRhsFeatureKeyBlockCorrect 0 := by exact Eq.refl true
private theorem check1 : CertRhsFeatureKeyBlockCorrect 1 := by exact Eq.refl true
private theorem check2 : CertRhsFeatureKeyBlockCorrect 2 := by exact Eq.refl true
private theorem check3 : CertRhsFeatureKeyBlockCorrect 3 := by exact Eq.refl true
private theorem check4 : CertRhsFeatureKeyBlockCorrect 4 := by exact Eq.refl true
private theorem check5 : CertRhsFeatureKeyBlockCorrect 5 := by exact Eq.refl true
private theorem check6 : CertRhsFeatureKeyBlockCorrect 6 := by exact Eq.refl true
private theorem check7 : CertRhsFeatureKeyBlockCorrect 7 := by exact Eq.refl true
private theorem check8 : CertRhsFeatureKeyBlockCorrect 8 := by exact Eq.refl true
private theorem check9 : CertRhsFeatureKeyBlockCorrect 9 := by exact Eq.refl true
private theorem check10 : CertRhsFeatureKeyBlockCorrect 10 := by exact Eq.refl true
private theorem check11 : CertRhsFeatureKeyBlockCorrect 11 := by exact Eq.refl true
private theorem check12 : CertRhsFeatureKeyBlockCorrect 12 := by exact Eq.refl true
private theorem check13 : CertRhsFeatureKeyBlockCorrect 13 := by exact Eq.refl true
private theorem check14 : CertRhsFeatureKeyBlockCorrect 14 := by exact Eq.refl true
private theorem check15 : CertRhsFeatureKeyBlockCorrect 15 := by exact Eq.refl true
private theorem check16 : CertRhsFeatureKeyBlockCorrect 16 := by exact Eq.refl true
private theorem check17 : CertRhsFeatureKeyBlockCorrect 17 := by exact Eq.refl true
private theorem check18 : CertRhsFeatureKeyBlockCorrect 18 := by exact Eq.refl true
private theorem check19 : CertRhsFeatureKeyBlockCorrect 19 := by exact Eq.refl true
private theorem check20 : CertRhsFeatureKeyBlockCorrect 20 := by exact Eq.refl true
private theorem check21 : CertRhsFeatureKeyBlockCorrect 21 := by exact Eq.refl true
private theorem check22 : CertRhsFeatureKeyBlockCorrect 22 := by exact Eq.refl true
private theorem check23 : CertRhsFeatureKeyBlockCorrect 23 := by exact Eq.refl true
private theorem check24 : CertRhsFeatureKeyBlockCorrect 24 := by exact Eq.refl true
private theorem check25 : CertRhsFeatureKeyBlockCorrect 25 := by exact Eq.refl true
private theorem check26 : CertRhsFeatureKeyBlockCorrect 26 := by exact Eq.refl true
private theorem check27 : CertRhsFeatureKeyBlockCorrect 27 := by exact Eq.refl true
private theorem check28 : CertRhsFeatureKeyBlockCorrect 28 := by exact Eq.refl true
private theorem check29 : CertRhsFeatureKeyBlockCorrect 29 := by exact Eq.refl true
private theorem check30 : CertRhsFeatureKeyBlockCorrect 30 := by exact Eq.refl true
private theorem check31 : CertRhsFeatureKeyBlockCorrect 31 := by exact Eq.refl true
private theorem check32 : CertRhsFeatureKeyBlockCorrect 32 := by exact Eq.refl true
private theorem check33 : CertRhsFeatureKeyBlockCorrect 33 := by exact Eq.refl true
private theorem check34 : CertRhsFeatureKeyBlockCorrect 34 := by exact Eq.refl true
private theorem check35 : CertRhsFeatureKeyBlockCorrect 35 := by exact Eq.refl true
private theorem check36 : CertRhsFeatureKeyBlockCorrect 36 := by exact Eq.refl true
private theorem check37 : CertRhsFeatureKeyBlockCorrect 37 := by exact Eq.refl true
private theorem check38 : CertRhsFeatureKeyBlockCorrect 38 := by exact Eq.refl true
private theorem check39 : CertRhsFeatureKeyBlockCorrect 39 := by exact Eq.refl true
private theorem check40 : CertRhsFeatureKeyBlockCorrect 40 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 41) : CertRhsFeatureKeyBlockCorrect i := by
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
