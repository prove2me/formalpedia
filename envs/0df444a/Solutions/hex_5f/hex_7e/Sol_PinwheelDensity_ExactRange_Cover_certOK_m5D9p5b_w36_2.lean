-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w36
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:42.797363+00:00
-- url     : https://prove2.me/submissions/2a475e73-0d55-4738-800c-5e3ecf62669f

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b9.hex_d1.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w36
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW36 = true := by
  first | rfl | decide
