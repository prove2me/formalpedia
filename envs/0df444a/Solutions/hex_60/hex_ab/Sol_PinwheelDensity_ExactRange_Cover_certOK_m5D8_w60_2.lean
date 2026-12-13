-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w60
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:19.663492+00:00
-- url     : https://prove2.me/submissions/cb1d3f60-9ffa-45b9-9dee-e60de817fd56

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_25.hex_6d.Def_PinwheelDensity_ExactRange_Cert_m5D8_w60
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W60 = true := by
  first | rfl | decide
