-- Prove2me | solution 2 for H65K.Edge.piece19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:01.493794+00:00
-- url     : https://prove2.me/submissions/34411bad-7b1b-45e0-9fd0-c8c82a2da529

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 19 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
