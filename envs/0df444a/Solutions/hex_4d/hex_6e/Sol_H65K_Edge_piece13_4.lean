-- Prove2me | solution 4 for H65K.Edge.piece13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:08:21.063727+00:00
-- url     : https://prove2.me/submissions/471d7404-4c27-4798-851b-489b14aa322b

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    H11K.pieceJ E 13 = true := by
  first | rfl | decide
