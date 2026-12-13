-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:36.866239+00:00
-- url     : https://prove2.me/submissions/6fb9d382-f0ae-4462-8888-73d68426a6f0

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b8.hex_ae.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w2
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W2 = true := by
  first | rfl | decide
