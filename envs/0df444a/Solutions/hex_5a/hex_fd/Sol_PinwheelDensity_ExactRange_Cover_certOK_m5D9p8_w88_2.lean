-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w88
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:21.335511+00:00
-- url     : https://prove2.me/submissions/ab9aeeef-5066-44cb-9b38-83c78b24c1fd

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f7.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w88
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W88 = true := by
  first | rfl | decide
