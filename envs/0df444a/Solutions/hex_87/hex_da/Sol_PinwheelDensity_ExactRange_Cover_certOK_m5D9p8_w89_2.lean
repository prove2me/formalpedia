-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w89
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:24.960882+00:00
-- url     : https://prove2.me/submissions/4c8daa66-4177-432d-9a03-40fdc0c0526a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_12.hex_ff.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w89
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W89 = true := by
  first | rfl | decide
