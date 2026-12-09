-- Prove2me | solution 1 for ProperDelayMajorization.stability_conjugacy_2x2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:20:39.955339+00:00
-- url     : https://prove2.me/submissions/17b08e18-030d-4d72-9a19-2108c3a2d4dc

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (a c s : Int) :
    let qePlus_1 := a + s - 2 * s
    let qePlus_2 := s + c - 2 * s
    let qeMinus_1 := a - s
    let qeMinus_2 := s - c
    qePlus_1 = qeMinus_1 ∧ qePlus_2 = -qeMinus_2 := by
  constructor <;> omega
