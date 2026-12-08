-- Prove2me | solution 2 for H65K.Edge.piece22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:00.845436+00:00
-- url     : https://prove2.me/submissions/408a1bd6-d8bb-476f-be53-c6ed931cf1ac

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 22 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
