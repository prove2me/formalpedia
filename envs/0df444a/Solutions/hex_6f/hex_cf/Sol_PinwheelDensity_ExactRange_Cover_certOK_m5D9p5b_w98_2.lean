-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w98
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:44.057219+00:00
-- url     : https://prove2.me/submissions/88a25e14-63a7-4a8b-a801-bcad0551dd54

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_65.hex_cc.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w98
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW98 = true := by
  first | rfl | decide
