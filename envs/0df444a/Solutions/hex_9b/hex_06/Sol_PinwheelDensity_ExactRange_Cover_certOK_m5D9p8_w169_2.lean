-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w169
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:15.412556+00:00
-- url     : https://prove2.me/submissions/847d185c-0b0f-4f55-9776-627c272283bc

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_86.hex_a2.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w169
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W169 = true := by
  first | rfl | decide
