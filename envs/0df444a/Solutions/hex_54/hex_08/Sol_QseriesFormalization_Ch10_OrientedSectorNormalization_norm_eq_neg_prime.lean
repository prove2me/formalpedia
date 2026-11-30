-- Prove2me | solution 1 for QseriesFormalization.Ch10.OrientedSectorNormalization.norm_eq_neg_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:36:16.800457+00:00
-- url     : https://prove2.me/submissions/c9baa886-8803-46c4-ab6c-303281effde8

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Theorems.hex_e3.hex_ad.Thm_QseriesFormalization_Ch10_PhiInt_norm_neg
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsZPowMul



set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
namespace OrientedSectorNormalization
theorem _root_.solution
    {p : Nat} {x : PhiInt} {c : GeometricSectorCert x}
    (o : OrientedSectorNormalization (p := p) x c)
    (hnorm : PhiInt.norm x = -(p : Int)) :
    PhiInt.norm o.oriented = -(p : Int) := by
  rcases o.eq_normalized_or_neg with h | h
  · rw [h, norm_epsZPowMul, hnorm]
  · rw [h, PhiInt.norm_neg, norm_epsZPowMul, hnorm]
end OrientedSectorNormalization
end QseriesFormalization.Ch10
