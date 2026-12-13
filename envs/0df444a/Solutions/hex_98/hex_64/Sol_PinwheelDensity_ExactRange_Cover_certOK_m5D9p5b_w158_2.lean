-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w158
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:11.982506+00:00
-- url     : https://prove2.me/submissions/aeaf3fd1-4dc8-4059-81cd-41ca3a4975d0

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_09.hex_f3.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w158
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW158 = true := by
  first | rfl | decide
