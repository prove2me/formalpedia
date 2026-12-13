-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w74
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:54.564703+00:00
-- url     : https://prove2.me/submissions/505bfb54-a4c9-40fa-84f5-823503127dd4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_a2.hex_5b.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w74
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W74 = true := by
  first | rfl | decide
