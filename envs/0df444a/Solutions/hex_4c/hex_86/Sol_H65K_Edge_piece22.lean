-- Prove2me | solution 1 for H65K.Edge.piece22
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T08:16:04.439615+00:00
-- url     : https://prove2.me/submissions/6c9e7c70-e256-4136-a140-4ddd6cfa94eb

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge

theorem solution :
    H11K.pieceJ E 22 = true := by
  decide +kernel
