-- Prove2me | solution 1 for QseriesFormalization.Ch10.norm_epsInvNatMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:21:13.755777+00:00
-- url     : https://prove2.me/submissions/b09eb60a-9436-42b2-afa7-48f0901743d4

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_6a.hex_76.Thm_QseriesFormalization_Ch10_norm_epsInvMul

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (n : Nat) (x : PhiInt) :
    PhiInt.norm (epsInvNatMul n x) = PhiInt.norm x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [epsInvNatMul, norm_epsInvMul, ih]
end QseriesFormalization.Ch10
