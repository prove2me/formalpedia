-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w47
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:19.876339+00:00
-- url     : https://prove2.me/submissions/8c330460-b5d9-4a34-b768-13ea331dafd5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_bc.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m5D8_w47
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W47 = true := by
  first | rfl | decide
