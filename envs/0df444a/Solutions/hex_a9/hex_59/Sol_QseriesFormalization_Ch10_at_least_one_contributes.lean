-- Prove2me | solution 1 for QseriesFormalization.Ch10.at_least_one_contributes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:30:33.724224+00:00
-- url     : https://prove2.me/submissions/acd22167-9f92-4435-a2af-7aebf446bb2c

import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Theorems.hex_41.hex_65.Thm_QseriesFormalization_Ch10_not_both_bad_iota

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    (x : PhiInt) (c : SectorCert x) (hx : toF4 x ≠ (0, 0)) :
    Contributes x c ∨ Contributes (PhiInt.star x) (reflectedSectorCert x c) := by
  by_cases h : BadIota x c
  · right
    intro hstar
    exact not_both_bad_iota x c hx ⟨h, hstar⟩
  · left
    exact h
end QseriesFormalization.Ch10
