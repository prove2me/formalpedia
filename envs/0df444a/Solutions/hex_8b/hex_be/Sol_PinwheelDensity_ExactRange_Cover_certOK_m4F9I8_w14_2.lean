-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:52.073704+00:00
-- url     : https://prove2.me/submissions/78d3d9ef-268a-46dd-8332-086b0f0bb3ff

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e8.hex_84.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w14
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I8W14 = true := by
  first | rfl | decide
