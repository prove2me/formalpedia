-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:36.62339+00:00
-- url     : https://prove2.me/submissions/1d778215-ab6a-4fca-a084-72c50d555fe3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_93.hex_0b.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w9
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W9 = true := by
  first | rfl | decide
