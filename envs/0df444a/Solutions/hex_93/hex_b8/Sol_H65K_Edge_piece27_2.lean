-- Prove2me | solution 2 for H65K.Edge.piece27
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:00.786617+00:00
-- url     : https://prove2.me/submissions/73654440-c1a1-4abf-8d04-5843fab344ff

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 27 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
