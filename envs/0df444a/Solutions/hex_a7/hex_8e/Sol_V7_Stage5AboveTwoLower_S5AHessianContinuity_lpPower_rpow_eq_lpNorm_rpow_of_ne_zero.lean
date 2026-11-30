-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AHessianContinuity.lpPower_rpow_eq_lpNorm_rpow_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:28:10.123558+00:00
-- url     : https://prove2.me/submissions/abd99015-1910-4a62-8252-bd378d87ad7d

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Theorems.hex_58.hex_a6.Thm_O3_Experimental_lpNorm_rpow_eq_lpPower
import Theorems.hex_77.hex_27.Thm_O3_Stage2RouteB_lpNorm_rpow_eq_lpPower
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
theorem _root_.solution {r a : ℝ}
    (hr : r ≠ 0) {d : ℕ} (x : Point d) (hx : x ≠ 0) :
    O3.lpPower r x ^ a = O3.lpNorm r x ^ (r * a) := by
  have hn : 0 < O3.lpNorm r x := O3.lpNorm_pos_of_ne_zero hx
  have hp := O3.Stage2RouteB.lpNorm_rpow_eq_lpPower (p := r) hr x
  rw [← hp, ← Real.rpow_mul hn.le]
end V7.Stage5AboveTwoLower.S5AHessianContinuity
