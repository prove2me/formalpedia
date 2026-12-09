-- Prove2me | solution 1 for ManyPts.herm_F49
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:48.968635+00:00
-- url     : https://prove2.me/submissions/abb0b098-da66-4705-8f08-42e7f17bda74

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : projPoints 7 0 1 8 = 344 := by decide
