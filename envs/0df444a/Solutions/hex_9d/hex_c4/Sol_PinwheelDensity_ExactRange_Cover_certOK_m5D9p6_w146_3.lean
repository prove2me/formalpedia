-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w146
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:25.901409+00:00
-- url     : https://prove2.me/submissions/7074218e-aa67-41e2-aa2e-6bb3a5ade282

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_72.hex_1a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w146
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W146 = true := by
  first | rfl | decide
