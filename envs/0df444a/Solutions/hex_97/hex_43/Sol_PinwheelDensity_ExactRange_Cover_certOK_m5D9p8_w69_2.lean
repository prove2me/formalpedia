-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w69
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:23.963678+00:00
-- url     : https://prove2.me/submissions/4d44b4bc-b9a8-4b2e-ac53-3e8be772a786

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_50.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w69
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W69 = true := by
  first | rfl | decide
