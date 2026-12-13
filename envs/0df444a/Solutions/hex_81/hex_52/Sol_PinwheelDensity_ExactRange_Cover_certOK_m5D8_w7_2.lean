-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:12.90477+00:00
-- url     : https://prove2.me/submissions/5334882f-e797-4b22-bbbd-8641c22c762c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e2.hex_b2.Def_PinwheelDensity_ExactRange_Cert_m5D8_w7
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W7 = true := by
  first | rfl | decide
