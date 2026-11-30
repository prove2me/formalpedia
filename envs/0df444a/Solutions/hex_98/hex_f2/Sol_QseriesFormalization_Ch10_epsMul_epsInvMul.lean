-- Prove2me | solution 1 for QseriesFormalization.Ch10.epsMul_epsInvMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:14:43.571538+00:00
-- url     : https://prove2.me/submissions/785f8bc3-a34b-4f6e-b88e-b3075c5cefa5

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_e6.hex_10.Thm_QseriesFormalization_Ch10_epsMul_eq_mul
import Theorems.hex_c5.hex_ba.Thm_QseriesFormalization_Ch10_epsInvMul_eq_mul
import Theorems.hex_da.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_eps_mul_epsInv


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x : PhiInt) : epsMul (epsInvMul x) = x := by
  rw [epsMul_eq_mul, epsInvMul_eq_mul]
  calc
    PhiInt.eps * (PhiInt.epsInv * x) =
        (PhiInt.eps * PhiInt.epsInv) * x := by ring
    _ = x := by rw [PhiInt.eps_mul_epsInv, one_mul]
end QseriesFormalization.Ch10
