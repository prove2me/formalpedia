-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w205
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:24.0713+00:00
-- url     : https://prove2.me/submissions/44e912aa-4c1f-4b21-93b2-e363bcc06807

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_1f.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w205
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W205 = true := by
  first | rfl | decide
