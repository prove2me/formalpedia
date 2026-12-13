-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:34.9119+00:00
-- url     : https://prove2.me/submissions/6b6abad3-399f-4fbb-b2de-1e448cba128c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b3.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m4D8_w12
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W12 = true := by
  first | rfl | decide
