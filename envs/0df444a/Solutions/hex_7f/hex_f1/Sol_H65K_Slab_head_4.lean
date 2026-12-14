-- Prove2me | solution 4 for H65K.Slab.head
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:09:47.406326+00:00
-- url     : https://prove2.me/submissions/1ec86a98-96b5-42c2-a7a0-8809db51b2c7

import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    Arb4.slabHeadOK S = true := by
  first | rfl | decide
