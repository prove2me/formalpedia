-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w44
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:24.882315+00:00
-- url     : https://prove2.me/submissions/e711032d-e68c-491e-98f4-4ed923d15f9a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_97.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m4D9_w44
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W44 = true := by
  first | rfl | decide
