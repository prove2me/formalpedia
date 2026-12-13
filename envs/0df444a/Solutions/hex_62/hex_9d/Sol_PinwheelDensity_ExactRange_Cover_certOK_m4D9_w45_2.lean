-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w45
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:24.671474+00:00
-- url     : https://prove2.me/submissions/10c49f16-742f-4b8d-bbec-429cc2a5b8e0

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_98.hex_e7.Def_PinwheelDensity_ExactRange_Cert_m4D9_w45
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W45 = true := by
  first | rfl | decide
