-- Prove2me | solution 1 for KilledVonMisesBridge.T13_polynomial_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:08:02.775259+00:00
-- url     : https://prove2.me/submissions/16e766df-496c-4910-b31a-17d6fa2d6d0d

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (s c : Rat) (hcirc : c * c + s * s = 1) :
    let sin2 := 2 * s * c
    let sin4 := 4 * s * c * (2 * c * c - 1)
    4 * sin2 - 2 * sin4 = 16 * s * s * s * c := by
  grind
