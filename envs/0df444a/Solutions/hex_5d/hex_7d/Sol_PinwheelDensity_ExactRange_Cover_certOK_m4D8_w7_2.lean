-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:14.560671+00:00
-- url     : https://prove2.me/submissions/07d0c4b8-db66-43a2-adaf-f291587df80f

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_66.hex_a2.Def_PinwheelDensity_ExactRange_Cert_m4D8_w7
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W7 = true := by
  first | rfl | decide
