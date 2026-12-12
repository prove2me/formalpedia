-- Prove2me | solution 1 for BealCycle13.non_sg_ell7_q29_43_kills_864a1_864b1_all_p1mod12_and_p11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:41:40.83352+00:00
-- url     : https://prove2.me/submissions/b89f9331-20f7-400b-945b-0cb4f6dc7d2b

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem solution :
    checkAuxCurveKill 7 29 26 6 true = true ∧
    checkAuxCurveKill 7 43 19 5 true = true := by
  decide
