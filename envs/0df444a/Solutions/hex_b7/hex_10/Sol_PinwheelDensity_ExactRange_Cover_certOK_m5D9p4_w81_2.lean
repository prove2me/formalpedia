-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w81
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:41.727275+00:00
-- url     : https://prove2.me/submissions/fef2b2f4-0d03-4ca9-9565-e32ce53d2100

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_6a.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w81
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W81 = true := by
  first | rfl | decide
