-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w208
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:16.055632+00:00
-- url     : https://prove2.me/submissions/5e3be2d3-d637-4aec-86ae-7a1cc50b604d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_07.hex_30.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w208
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W208 = true := by
  first | rfl | decide
