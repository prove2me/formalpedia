-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w45
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:53.326032+00:00
-- url     : https://prove2.me/submissions/7a4fe28a-8f31-48a1-813e-d9d3e76f0038

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_77.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w45
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W45 = true := by
  first | rfl | decide
