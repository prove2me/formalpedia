-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w75
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:23.940281+00:00
-- url     : https://prove2.me/submissions/484fb31e-235d-4163-a7cf-80571b1a9cc5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_bf.hex_70.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w75
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W75 = true := by
  first | rfl | decide
