-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w68
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:44.224038+00:00
-- url     : https://prove2.me/submissions/7e38830b-72e0-448c-9fe1-3febe643821d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_cf.hex_9d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w68
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW68 = true := by
  first | rfl | decide
