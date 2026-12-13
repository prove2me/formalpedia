-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w171
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:23.479597+00:00
-- url     : https://prove2.me/submissions/a2a25f3f-b25a-4bc9-9d57-894171cb33b4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_5c.hex_25.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w171
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W171 = true := by
  first | rfl | decide
