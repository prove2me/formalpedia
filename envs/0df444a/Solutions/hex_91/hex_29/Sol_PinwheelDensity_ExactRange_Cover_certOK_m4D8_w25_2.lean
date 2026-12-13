-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:34.258044+00:00
-- url     : https://prove2.me/submissions/a6710398-3a9c-4b52-ac90-291d6f0fc3da

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_6c.hex_b9.Def_PinwheelDensity_ExactRange_Cert_m4D8_w25
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W25 = true := by
  first | rfl | decide
