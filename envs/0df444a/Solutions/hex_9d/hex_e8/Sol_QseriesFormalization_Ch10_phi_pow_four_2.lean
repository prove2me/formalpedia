-- Prove2me | solution 2 for QseriesFormalization.Ch10.phi_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:13.173138+00:00
-- url     : https://prove2.me/submissions/9ba5bb52-a6ff-4d79-a0d2-e260dc662335

import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
theorem solution : PhiInt.phi ^ 4 = PhiInt.mk 2 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
