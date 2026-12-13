-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w62
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:25.090683+00:00
-- url     : https://prove2.me/submissions/4d0f5b9f-8c63-403c-97ed-4f7aaa83ff18

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f6.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w62
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W62 = true := by
  first | rfl | decide
