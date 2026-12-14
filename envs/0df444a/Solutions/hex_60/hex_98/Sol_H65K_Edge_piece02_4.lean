-- Prove2me | solution 4 for H65K.Edge.piece02
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:00:58.20385+00:00
-- url     : https://prove2.me/submissions/bc1189f3-b82f-4e2e-a82f-5bb3ea1bff26

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    H11K.pieceJ E 2 = true := by
  first | rfl | decide
