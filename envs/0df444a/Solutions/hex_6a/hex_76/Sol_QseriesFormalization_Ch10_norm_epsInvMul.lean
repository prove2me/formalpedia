-- Prove2me | solution 1 for QseriesFormalization.Ch10.norm_epsInvMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:13:46.251142+00:00
-- url     : https://prove2.me/submissions/8fa3b630-1a6b-4326-a784-5a5e83a22d32

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_c5.hex_ba.Thm_QseriesFormalization_Ch10_epsInvMul_eq_mul
import Theorems.hex_98.hex_73.Thm_QseriesFormalization_Ch10_PhiInt_norm_epsInv


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x : PhiInt) :
    PhiInt.norm (epsInvMul x) = PhiInt.norm x := by
  rw [epsInvMul_eq_mul, PhiInt.norm_mul, PhiInt.norm_epsInv, one_mul]
end QseriesFormalization.Ch10
