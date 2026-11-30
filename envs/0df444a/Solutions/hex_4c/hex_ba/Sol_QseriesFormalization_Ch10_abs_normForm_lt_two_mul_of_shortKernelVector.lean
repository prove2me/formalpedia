-- Prove2me | solution 1 for QseriesFormalization.Ch10.abs_normForm_lt_two_mul_of_shortKernelVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:16:59.513168+00:00
-- url     : https://prove2.me/submissions/d0120c0d-a4f2-44b7-80ad-824bf671dea0

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Theorems.hex_3a.hex_07.Thm_QseriesFormalization_Ch10_four_mul_abs_normForm_le_five_mul_sq

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : 0 < p) {t : ZMod p} (v : ShortKernelVector p t) :
    |v.x ^ 2 + v.x * v.y - v.y ^ 2| < 2 * (p : Int) := by
  have hbox := four_mul_abs_normForm_le_five_mul_sq
    v.abs_x_le v.abs_y_le
  have hsqrt_nat : (Nat.sqrt p) ^ 2 ≤ p := Nat.sqrt_le' p
  have hsqrt_int : ((Nat.sqrt p : Int) ^ 2) ≤ (p : Int) := by
    exact_mod_cast hsqrt_nat
  have hp_int : 0 < (p : Int) := by exact_mod_cast hp
  nlinarith
end QseriesFormalization.Ch10
