-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:41.102514+00:00
-- url     : https://prove2.me/submissions/9337569e-c153-4da1-a291-da452d3a747b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_90.hex_b1.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w5
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9pAW5 = true := by
  first | rfl | decide
