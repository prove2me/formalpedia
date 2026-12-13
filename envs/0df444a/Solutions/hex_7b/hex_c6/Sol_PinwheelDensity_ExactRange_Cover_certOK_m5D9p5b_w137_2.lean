-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w137
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:12.342697+00:00
-- url     : https://prove2.me/submissions/95cfdd3d-23f9-4c26-ae0d-09cc678b7e8a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_06.hex_55.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w137
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW137 = true := by
  first | rfl | decide
