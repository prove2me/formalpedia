-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w33
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:16.363111+00:00
-- url     : https://prove2.me/submissions/c983d994-d899-4453-a1f2-0c096c63b3f1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_73.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m5D8_w33
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W33 = true := by
  first | rfl | decide
