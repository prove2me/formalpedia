-- Prove2me | solution 1 for KilledVonMisesBridge.T_adj_step_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:08:25.728159+00:00
-- url     : https://prove2.me/submissions/8ed34cb9-9085-4f43-9a6a-85153820892b

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (s sk : Rat) :
    let cos2k := 1 - 2 * sk * sk
    2 * s - 2 * cos2k * s = 4 * s * sk * sk := by
  grind
