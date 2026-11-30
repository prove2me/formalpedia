-- Prove2me | solution 1 for QseriesFormalization.Ch10.iota_star_eq_zero_of_iota_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:16:38.720024+00:00
-- url     : https://prove2.me/submissions/30d170de-c4d0-4d32-aa60-3a07f901741b

import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Theorems.hex_79.hex_7d.Thm_QseriesFormalization_Ch10_iota_reflection


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    (x : PhiInt) (c : SectorCert x) (hx : toF4 x ≠ (0, 0))
    (h : iotaCert x c = 2) :
    iotaCert (PhiInt.star x) (reflectedSectorCert x c) = 0 := by
  rw [iota_reflection x c hx, h]
  decide
end QseriesFormalization.Ch10
