-- Prove2me | solution 4 for H65K.Edge.piece39
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:08:20.360297+00:00
-- url     : https://prove2.me/submissions/5dbe51b9-c525-41ff-aeab-bf9ffd35f6ab

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    H11K.pieceJ E 39 = true := by
  first | rfl | decide
