-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w42
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:19.141351+00:00
-- url     : https://prove2.me/submissions/1f08728a-04dd-41ab-8fdd-b0fdd3e67d11

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ae.hex_a1.Def_PinwheelDensity_ExactRange_Cert_m5D8_w42
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W42 = true := by
  first | rfl | decide
