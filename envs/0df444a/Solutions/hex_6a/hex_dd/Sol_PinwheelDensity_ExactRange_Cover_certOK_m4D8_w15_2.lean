-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:32.120283+00:00
-- url     : https://prove2.me/submissions/4ff6a912-e639-47e6-8481-0896f433c369

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_2a.hex_22.Def_PinwheelDensity_ExactRange_Cert_m4D8_w15
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W15 = true := by
  first | rfl | decide
