-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w29
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:43.387944+00:00
-- url     : https://prove2.me/submissions/42722ea7-cdae-4a02-8032-0c2434044656

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ba.hex_62.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w29
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW29 = true := by
  first | rfl | decide
