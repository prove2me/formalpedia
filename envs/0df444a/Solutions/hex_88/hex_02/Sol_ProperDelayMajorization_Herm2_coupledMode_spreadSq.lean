-- Prove2me | solution 1 for ProperDelayMajorization.Herm2.coupledMode_spreadSq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:19:59.64542+00:00
-- url     : https://prove2.me/submissions/79f4dba7-237f-4aa8-b3b9-3ed59bab5ec0

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (d : Int) : (coupledMode d).spreadSq = 4 * (d * d) := by
  dsimp only [coupledMode, spreadSq, GInt.normSq]
  simp [Int.neg_mul_neg]
