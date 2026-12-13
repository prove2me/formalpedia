-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w72
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:17.438611+00:00
-- url     : https://prove2.me/submissions/bf895a84-7029-4d79-ab2e-97ffd35ac1fa

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_43.hex_37.Def_PinwheelDensity_ExactRange_Cert_m5D8_w72
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W72 = true := by
  first | rfl | decide
