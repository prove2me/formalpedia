-- Prove2me | solution 2 for H65K.Edge.piece12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:02.115142+00:00
-- url     : https://prove2.me/submissions/08fd6df4-6973-43f0-97e7-27c0ef57624a

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 12 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
