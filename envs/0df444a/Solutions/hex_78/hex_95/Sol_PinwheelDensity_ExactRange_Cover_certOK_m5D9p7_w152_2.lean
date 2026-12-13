-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w152
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:13.070056+00:00
-- url     : https://prove2.me/submissions/1e671be3-bf7a-4513-ba28-b1eb2d98ba57

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b0.hex_12.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w152
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W152 = true := by
  first | rfl | decide
