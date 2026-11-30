-- Prove2me | solution 1 for QseriesFormalization.Ch10.exists_norm_one_quotient_of_same_normLine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:57:55.381919+00:00
-- url     : https://prove2.me/submissions/88a23fdc-aab1-46d5-ba4f-b09b4e66e311

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Theorems.hex_2f.hex_b5.Thm_QseriesFormalization_Ch10_mul_star_mod_eq_zero_of_same_normLine
import Theorems.hex_36.hex_52.Thm_QseriesFormalization_Ch10_exists_norm_one_quotient_of_mul_star_mod_eq_zero

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {t : ZMod p} (ht : (5 : ZMod p) = t ^ 2) {x y : PhiInt}
    (hxnorm : PhiInt.norm x = -(p : Int))
    (hynorm : PhiInt.norm y = -(p : Int))
    (hline :
      (normLineMinus p t x = 0 ∧ normLineMinus p t y = 0) ∨
      (normLinePlus p t x = 0 ∧ normLinePlus p t y = 0)) :
    ∃ u : PhiInt, PhiInt.norm u = 1 ∧ y = u * x := by
  apply exists_norm_one_quotient_of_mul_star_mod_eq_zero hp hxnorm hynorm
  exact mul_star_mod_eq_zero_of_same_normLine hp hp10 ht hline
end QseriesFormalization.Ch10
