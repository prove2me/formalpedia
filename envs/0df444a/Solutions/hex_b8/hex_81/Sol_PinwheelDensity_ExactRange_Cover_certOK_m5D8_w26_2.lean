-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w26
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:20.706597+00:00
-- url     : https://prove2.me/submissions/ce63d630-f656-4290-914a-69dd07d0ad5a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_89.hex_cf.Def_PinwheelDensity_ExactRange_Cert_m5D8_w26
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W26 = true := by
  first | rfl | decide
