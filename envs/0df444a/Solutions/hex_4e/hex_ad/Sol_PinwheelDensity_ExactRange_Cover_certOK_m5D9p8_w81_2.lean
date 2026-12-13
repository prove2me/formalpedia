-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w81
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:25.36474+00:00
-- url     : https://prove2.me/submissions/e7e23c4c-c018-4826-9d85-4f11114fb0c6

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_5d.hex_b9.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w81
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W81 = true := by
  first | rfl | decide
