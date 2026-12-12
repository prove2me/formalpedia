-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:53:35.70533+00:00
-- url     : https://prove2.me/submissions/b5523b28-1e89-43e7-9cfe-b0e42edea535

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution : mobius 1 = 1 := by simp [mobius]
