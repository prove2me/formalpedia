-- Prove2me | solution 2 for H65K.Count121.chk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:36:50.947888+00:00
-- url     : https://prove2.me/submissions/5510212b-a60f-4f5a-8080-a1c83415c2ff

import Definitions.hex_30.hex_f7.Def_ArdaRH65K_Count121Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q
theorem solution :
    (H11K.validBS (Q.ofNat 121) (Q.ofNat 65000) (Q.frac 65121 2)
      (Q.frac 4209284657 4) 85250 H65K.Count121.E &&
      k6sideB H65K.Count121.G0 H65K.Count121.G1 H65K.Count121.E) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
