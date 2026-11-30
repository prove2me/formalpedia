-- Prove2me | solution 1 for H65K.Edge.piece34
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T08:26:55.565885+00:00
-- url     : https://prove2.me/submissions/741780f3-c31e-4e46-8642-0097a5263224

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge

theorem solution :
    H11K.pieceJ E 34 = true := by
  decide +kernel
