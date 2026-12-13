-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w78
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:16.650478+00:00
-- url     : https://prove2.me/submissions/d389a837-d632-4055-82d5-6af9af37c7e1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_8c.hex_cf.Def_PinwheelDensity_ExactRange_Cert_m5D8_w78
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W78 = true := by
  first | rfl | decide
