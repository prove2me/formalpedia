-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w95
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:00.011912+00:00
-- url     : https://prove2.me/submissions/b544ef59-dc7a-43c0-b8e4-8bfb4fa2db78

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_29.hex_15.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w95
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W95 = true := by
  first | rfl | decide
