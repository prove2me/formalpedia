-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w93
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:23.896429+00:00
-- url     : https://prove2.me/submissions/9b10966a-7dfa-4154-bf6f-da14838d85c0

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b5.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w93
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W93 = true := by
  first | rfl | decide
