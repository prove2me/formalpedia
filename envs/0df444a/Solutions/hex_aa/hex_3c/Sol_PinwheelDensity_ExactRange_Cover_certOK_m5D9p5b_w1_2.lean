-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:50.793899+00:00
-- url     : https://prove2.me/submissions/c7014e53-a550-4b49-b915-ef3f49d3317a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_79.hex_40.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w1
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW1 = true := by
  first | rfl | decide
