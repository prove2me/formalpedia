-- Prove2me | solution 4 for H65K.Count121.chk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:58.829616+00:00
-- url     : https://prove2.me/submissions/c3b40bcf-ccf8-4a9d-94da-7a1e68f4b1b6

import Definitions.hex_30.hex_f7.Def_ArdaRH65K_Count121Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (H11K.validBS (Q.ofNat 121) (Q.ofNat 65000) (Q.frac 65121 2)
      (Q.frac 4209284657 4) 85250 H65K.Count121.E &&
      k6sideB H65K.Count121.G0 H65K.Count121.G1 H65K.Count121.E) = true := by
  first | rfl | decide
