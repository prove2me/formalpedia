-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w27
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:36.524853+00:00
-- url     : https://prove2.me/submissions/ad2ccd27-745b-4184-8512-d2309bfc2646

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c3.hex_9e.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w27
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I5W27 = true := by
  first | rfl | decide
