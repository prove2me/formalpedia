-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w151
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:14.391568+00:00
-- url     : https://prove2.me/submissions/60b489bc-60aa-4517-a298-f2adcca341e3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_65.hex_77.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w151
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W151 = true := by
  first | rfl | decide
