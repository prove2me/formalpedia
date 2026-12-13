-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w27
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:33.598594+00:00
-- url     : https://prove2.me/submissions/05594fc9-4db2-44d2-9ea7-3e9ca398bccb

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_4e.hex_24.Def_PinwheelDensity_ExactRange_Cert_m4D8_w27
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W27 = true := by
  first | rfl | decide
