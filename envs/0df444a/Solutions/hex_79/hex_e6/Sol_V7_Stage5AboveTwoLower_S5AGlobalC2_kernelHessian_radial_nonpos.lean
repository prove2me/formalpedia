-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.kernelHessian_radial_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:46:41.186518+00:00
-- url     : https://prove2.me/submissions/2b3adce7-d3e6-41ad-adc0-d23738837748

import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Theorems.hex_9c.hex_9f.Thm_O3_lpPower_nonneg


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (_hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r)
    {d : ℕ} (x e : Point d) :
    4 * theta * (2 * theta / r - 1) * r *
        O3.lpPower r x ^ (2 * theta / r - 2) *
        O3.pairing (O3.powerDualityMap r x) e ^ (2 : ℕ) ≤ 0 := by
  have hr0 : 0 < r := by linarith
  have hcoef : 2 * theta / r - 1 < 0 := by
    rw [sub_lt_zero, div_lt_one hr0]
    exact htr
  have hpow : 0 ≤ O3.lpPower r x ^ (2 * theta / r - 2) :=
    Real.rpow_nonneg (O3.lpPower_nonneg r x) _
  have hsquare : 0 ≤ O3.pairing (O3.powerDualityMap r x) e ^ (2 : ℕ) :=
    sq_nonneg _
  rw [show
      4 * theta * (2 * theta / r - 1) * r *
          O3.lpPower r x ^ (2 * theta / r - 2) *
          O3.pairing (O3.powerDualityMap r x) e ^ (2 : ℕ) =
        (2 * theta / r - 1) *
          ((4 * theta * r) * O3.lpPower r x ^ (2 * theta / r - 2) *
            O3.pairing (O3.powerDualityMap r x) e ^ (2 : ℕ)) by ring]
  have hfourtheta : 0 ≤ 4 * theta :=
    mul_nonneg (by norm_num) (by linarith)
  have hbase : 0 ≤ 4 * theta * r := mul_nonneg hfourtheta hr0.le
  exact mul_nonpos_of_nonpos_of_nonneg hcoef.le
    (mul_nonneg (mul_nonneg hbase hpow) hsquare)
end V7.Stage5AboveTwoLower.S5AGlobalC2
