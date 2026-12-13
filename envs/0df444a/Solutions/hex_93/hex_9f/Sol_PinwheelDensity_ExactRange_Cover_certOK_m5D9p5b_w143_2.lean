-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w143
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:12.434415+00:00
-- url     : https://prove2.me/submissions/4b3d9ce1-1bcc-4c8e-9ce3-bf68d1ef0cc9

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_58.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w143
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW143 = true := by
  first | rfl | decide
