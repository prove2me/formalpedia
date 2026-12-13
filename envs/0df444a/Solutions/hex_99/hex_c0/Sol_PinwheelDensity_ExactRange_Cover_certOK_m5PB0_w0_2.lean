-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5PB0_w0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:31.966787+00:00
-- url     : https://prove2.me/submissions/ebb66280-915b-4ee7-a1b3-0dce113b6733

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_18.hex_2b.Def_PinwheelDensity_ExactRange_Cert_m5PB0_w0
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5PB0W0 = true := by
  first | rfl | decide
