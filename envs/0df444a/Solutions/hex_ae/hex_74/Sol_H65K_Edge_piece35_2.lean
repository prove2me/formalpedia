-- Prove2me | solution 2 for H65K.Edge.piece35
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:00.622508+00:00
-- url     : https://prove2.me/submissions/8c848c6c-a139-4918-8686-abb8e9bbbd74

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 35 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
