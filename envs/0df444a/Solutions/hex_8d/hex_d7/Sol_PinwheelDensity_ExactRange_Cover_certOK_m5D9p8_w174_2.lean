-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w174
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:15.714+00:00
-- url     : https://prove2.me/submissions/36d98911-6a6f-4d01-b0d7-ea135f7d8294

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f1.hex_67.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w174
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W174 = true := by
  first | rfl | decide
