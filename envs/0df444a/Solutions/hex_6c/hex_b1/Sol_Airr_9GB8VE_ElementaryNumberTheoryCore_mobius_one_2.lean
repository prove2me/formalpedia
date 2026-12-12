-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:58:17.496277+00:00
-- url     : https://prove2.me/submissions/eed3000a-5e02-4b4d-b7cf-2ca91e16c8c9

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution : mobius 1 = 1 := by simp [mobius]
