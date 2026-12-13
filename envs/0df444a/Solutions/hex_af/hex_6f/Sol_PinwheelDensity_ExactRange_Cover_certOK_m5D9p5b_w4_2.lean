-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:53.663382+00:00
-- url     : https://prove2.me/submissions/2085fe18-e68d-4c20-9015-03251229b59c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_3d.hex_f0.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w4
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW4 = true := by
  first | rfl | decide
