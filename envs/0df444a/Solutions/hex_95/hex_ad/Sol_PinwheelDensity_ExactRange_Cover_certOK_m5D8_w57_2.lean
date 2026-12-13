-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w57
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:19.277811+00:00
-- url     : https://prove2.me/submissions/67bebda7-09d5-4078-b03e-86958c75cbb3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_31.hex_1b.Def_PinwheelDensity_ExactRange_Cert_m5D8_w57
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W57 = true := by
  first | rfl | decide
