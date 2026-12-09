-- Prove2me | solution 1 for ManyPts.herm_F4
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:41.204577+00:00
-- url     : https://prove2.me/submissions/13db1d1d-aed9-467e-afdd-9782b6fe6819

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution  : projPoints 2 1 1 3 = 9 := by decide
