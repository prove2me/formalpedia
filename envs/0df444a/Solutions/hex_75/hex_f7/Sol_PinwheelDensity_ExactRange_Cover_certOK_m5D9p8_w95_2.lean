-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w95
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:04.811892+00:00
-- url     : https://prove2.me/submissions/4d95dc8a-facc-414d-a998-96a08b34fd92

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_8b.hex_f4.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w95
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W95 = true := by
  first | rfl | decide
