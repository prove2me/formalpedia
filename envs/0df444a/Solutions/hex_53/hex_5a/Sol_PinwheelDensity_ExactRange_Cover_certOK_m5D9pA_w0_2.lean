-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:41.32859+00:00
-- url     : https://prove2.me/submissions/4f08e6b9-646d-412f-a9a0-f462473af416

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_7e.hex_a2.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w0
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9pAW0 = true := by
  first | rfl | decide
