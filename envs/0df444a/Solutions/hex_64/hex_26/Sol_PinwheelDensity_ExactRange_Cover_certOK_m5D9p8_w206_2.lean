-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w206
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:15.452341+00:00
-- url     : https://prove2.me/submissions/dbf878ca-12f2-4ab4-bd3a-15af9977b7b6

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_a4.hex_80.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w206
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W206 = true := by
  first | rfl | decide
