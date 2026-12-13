-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:43.505552+00:00
-- url     : https://prove2.me/submissions/bb69bb31-f3d6-4829-899a-a282364a8e2e

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_94.hex_a2.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w20
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW20 = true := by
  first | rfl | decide
