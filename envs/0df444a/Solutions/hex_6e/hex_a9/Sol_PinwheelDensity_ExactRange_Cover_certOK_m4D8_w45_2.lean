-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w45
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:34.149822+00:00
-- url     : https://prove2.me/submissions/48e7791e-047c-4188-98c1-0b1d200d7963

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_a4.hex_53.Def_PinwheelDensity_ExactRange_Cert_m4D8_w45
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W45 = true := by
  first | rfl | decide
