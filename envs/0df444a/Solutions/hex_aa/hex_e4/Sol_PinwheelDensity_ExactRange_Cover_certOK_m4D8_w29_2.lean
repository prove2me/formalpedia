-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w29
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:32.148696+00:00
-- url     : https://prove2.me/submissions/e5ce6673-104e-45b5-9120-b81736ee0f84

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_0a.hex_94.Def_PinwheelDensity_ExactRange_Cert_m4D8_w29
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W29 = true := by
  first | rfl | decide
