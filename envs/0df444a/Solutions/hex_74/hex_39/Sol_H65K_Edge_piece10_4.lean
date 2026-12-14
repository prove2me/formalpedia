-- Prove2me | solution 4 for H65K.Edge.piece10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:08:21.084647+00:00
-- url     : https://prove2.me/submissions/0a37702a-e373-4118-a57a-63c2fe36c5a3

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    H11K.pieceJ E 10 = true := by
  first | rfl | decide
