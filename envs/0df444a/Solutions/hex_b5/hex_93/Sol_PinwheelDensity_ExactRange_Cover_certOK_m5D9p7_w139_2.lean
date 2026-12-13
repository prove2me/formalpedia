-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w139
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:12.639042+00:00
-- url     : https://prove2.me/submissions/2715ee32-c888-41e4-9d98-0b4d071dc30c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_88.hex_84.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w139
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W139 = true := by
  first | rfl | decide
