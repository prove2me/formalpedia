-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w129
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:28:37.761285+00:00
-- url     : https://prove2.me/submissions/b1c55f18-4abf-4c8f-9dce-6a69c3851ad5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_bb.hex_9a.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w129
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW129 = true := by
  first | rfl | decide
