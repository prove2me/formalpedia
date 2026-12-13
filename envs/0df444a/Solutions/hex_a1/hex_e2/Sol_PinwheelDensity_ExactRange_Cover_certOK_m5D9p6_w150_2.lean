-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w150
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:41.957023+00:00
-- url     : https://prove2.me/submissions/3c23150e-b104-475b-b8a1-99da909a26df

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_15.hex_b7.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w150
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W150 = true := by
  first | rfl | decide
