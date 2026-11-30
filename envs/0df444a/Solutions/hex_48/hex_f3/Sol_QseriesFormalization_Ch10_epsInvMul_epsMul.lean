-- Prove2me | solution 1 for QseriesFormalization.Ch10.epsInvMul_epsMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:44:48.529038+00:00
-- url     : https://prove2.me/submissions/f5291603-b7db-49f4-9c82-aad2af3b2f8f

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_e6.hex_10.Thm_QseriesFormalization_Ch10_epsMul_eq_mul
import Theorems.hex_c5.hex_ba.Thm_QseriesFormalization_Ch10_epsInvMul_eq_mul
import Theorems.hex_fb.hex_76.Thm_QseriesFormalization_Ch10_PhiInt_epsInv_mul_eps


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x : PhiInt) : epsInvMul (epsMul x) = x := by
  rw [epsMul_eq_mul, epsInvMul_eq_mul]
  calc
    PhiInt.epsInv * (PhiInt.eps * x) =
        (PhiInt.epsInv * PhiInt.eps) * x := by ring
    _ = x := by rw [PhiInt.epsInv_mul_eps, one_mul]
end QseriesFormalization.Ch10
