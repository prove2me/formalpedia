-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w63
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:41.754935+00:00
-- url     : https://prove2.me/submissions/6d1f21cd-ea4d-47ef-9fa5-5ff31ab435c5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_70.hex_a0.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w63
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W63 = true := by
  first | rfl | decide
