-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w74
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:04.944255+00:00
-- url     : https://prove2.me/submissions/dfbb69c8-0b78-4746-a4fa-ee70770aabaf

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_1a.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w74
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W74 = true := by
  first | rfl | decide
