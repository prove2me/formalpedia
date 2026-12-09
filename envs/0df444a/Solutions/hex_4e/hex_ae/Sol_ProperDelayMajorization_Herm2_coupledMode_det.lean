-- Prove2me | solution 1 for ProperDelayMajorization.Herm2.coupledMode_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:19:48.128622+00:00
-- url     : https://prove2.me/submissions/b1538755-ff65-496a-886f-53ffb0744d53

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (d : Int) : (coupledMode d).det = 0 := by
  dsimp only [coupledMode, det, GInt.normSq]
  simp [Int.neg_mul_neg]
