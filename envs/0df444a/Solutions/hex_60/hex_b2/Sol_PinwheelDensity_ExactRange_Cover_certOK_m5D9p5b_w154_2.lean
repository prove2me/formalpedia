-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w154
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:12.032531+00:00
-- url     : https://prove2.me/submissions/29585a79-60c4-4d65-ac2d-32c443eccf52

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_9e.hex_9b.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w154
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW154 = true := by
  first | rfl | decide
