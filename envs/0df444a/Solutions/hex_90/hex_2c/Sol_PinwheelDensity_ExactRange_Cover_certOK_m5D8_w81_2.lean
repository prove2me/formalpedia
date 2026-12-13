-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w81
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:18.856216+00:00
-- url     : https://prove2.me/submissions/c9deb767-9f85-47ef-8ad5-2c65d353d631

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_7b.hex_4a.Def_PinwheelDensity_ExactRange_Cert_m5D8_w81
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W81 = true := by
  first | rfl | decide
