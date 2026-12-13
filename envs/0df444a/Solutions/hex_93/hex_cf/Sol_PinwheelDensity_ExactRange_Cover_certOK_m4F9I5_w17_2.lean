-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w17
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:36.882217+00:00
-- url     : https://prove2.me/submissions/377a31cb-8280-4740-b3bd-5fe30e2dbb63

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_83.hex_58.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w17
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I5W17 = true := by
  first | rfl | decide
