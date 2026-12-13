-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:19.869615+00:00
-- url     : https://prove2.me/submissions/6f73e419-0f28-4c1c-8fcc-a61069e81edd

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_92.hex_84.Def_PinwheelDensity_ExactRange_Cert_m5D8_w41
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W41 = true := by
  first | rfl | decide
