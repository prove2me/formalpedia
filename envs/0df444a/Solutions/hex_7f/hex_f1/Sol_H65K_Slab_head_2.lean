-- Prove2me | solution 2 for H65K.Slab.head
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:30.120893+00:00
-- url     : https://prove2.me/submissions/d5fe2ccb-1e8f-49cb-82e2-aca5ad4c2b39

import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
theorem solution :
    Arb4.slabHeadOK S = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
