-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w80
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:03.827478+00:00
-- url     : https://prove2.me/submissions/f7276f70-8e5a-42ba-9671-148c929f21dd

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_49.hex_ce.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w80
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W80 = true := by
  first | rfl | decide
