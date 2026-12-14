-- Prove2me | solution 4 for H65K.Slab.cell01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:00:58.115115+00:00
-- url     : https://prove2.me/submissions/c90706f2-ba46-4632-b982-96b4f52bfb2c

import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    Arb4.cellOK S 1 = true := by
  first | rfl | decide
