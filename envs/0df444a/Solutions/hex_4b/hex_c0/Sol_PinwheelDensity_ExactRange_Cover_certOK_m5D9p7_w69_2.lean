-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w69
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:03.519302+00:00
-- url     : https://prove2.me/submissions/7b58d40d-0439-4327-8df2-8034fc28be6c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b4.hex_35.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w69
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W69 = true := by
  first | rfl | decide
