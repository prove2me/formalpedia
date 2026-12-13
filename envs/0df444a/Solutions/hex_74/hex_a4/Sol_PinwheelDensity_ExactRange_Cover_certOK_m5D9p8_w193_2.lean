-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w193
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:23.798191+00:00
-- url     : https://prove2.me/submissions/e987ed56-00aa-4064-9f84-4e5d2963fb5d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ad.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w193
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W193 = true := by
  first | rfl | decide
