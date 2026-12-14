-- Prove2me | solution 4 for H65K.Slab.cell05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:58:44.625254+00:00
-- url     : https://prove2.me/submissions/0f40b31e-26e2-4a27-95be-b55fcd33c265

import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    Arb4.cellOK S 5 = true := by
  first | rfl | decide
