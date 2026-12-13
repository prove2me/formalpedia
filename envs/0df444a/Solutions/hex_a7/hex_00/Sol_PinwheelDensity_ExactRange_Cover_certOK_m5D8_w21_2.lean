-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:14.793512+00:00
-- url     : https://prove2.me/submissions/44baffcb-b65c-4558-bc5e-9a8c11d8891c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_2e.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m5D8_w21
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W21 = true := by
  first | rfl | decide
