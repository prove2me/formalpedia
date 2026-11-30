-- Prove2me | solution 1 for QseriesFormalization.Ch10.phi_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:13:24.414119+00:00
-- url     : https://prove2.me/submissions/d2e6ac8a-39c9-4bad-aa7b-03b945be2e75

import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
import Theorems.hex_eb.hex_8b.Thm_QseriesFormalization_Ch10_phi_pow_two

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution : PhiInt.phi ^ 4 = PhiInt.mk 2 3 := by
  calc
    PhiInt.phi ^ 4 = (PhiInt.phi ^ 2) * (PhiInt.phi ^ 2) := by ring
    _ = PhiInt.mk 1 1 * PhiInt.mk 1 1 := by rw [phi_pow_two]
    _ = PhiInt.mk 2 3 := by rfl
end QseriesFormalization.Ch10
