-- Prove2me | solution 1 for KilledVonMisesBridge.T24_polynomial_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:08:14.343643+00:00
-- url     : https://prove2.me/submissions/64139b79-8933-4ff4-b364-01942ae991b2

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (s c : Rat) :
    let sin2 := 2 * s * c
    let sin6 := 3 * sin2 - 4 * sin2 * sin2 * sin2
    6 * sin2 - 2 * sin6 = 64 * s * s * s * c * c * c := by
  grind
