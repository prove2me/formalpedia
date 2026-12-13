-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w28
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:34.136914+00:00
-- url     : https://prove2.me/submissions/758b5063-7801-4b9e-b3b7-3ff4040db354

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_60.hex_85.Def_PinwheelDensity_ExactRange_Cert_m4D8_w28
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W28 = true := by
  first | rfl | decide
