-- Prove2me | solution 1 for HigherDimSparseRulers.cert2D_m16_c2_lt_242199
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:42:47.661345+00:00
-- url     : https://prove2.me/submissions/08e1fe9a-3c39-435f-92eb-bb6daed17522

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution :
    massNum16 * massNum16 * D16 * (100000 : Nat) ^ 2 <
    massDen16 * massDen16 * floorNum16 * (242199 : Nat) ^ 2 := by
  decide
