-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w67
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:49.729047+00:00
-- url     : https://prove2.me/submissions/80b05de4-7b27-4344-9849-056e31790db4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_10.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w67
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I8W67 = true := by
  first | rfl | decide
