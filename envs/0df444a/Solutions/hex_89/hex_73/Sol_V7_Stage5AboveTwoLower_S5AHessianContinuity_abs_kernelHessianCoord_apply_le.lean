-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AHessianContinuity.abs_kernelHessianCoord_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:44:38.396913+00:00
-- url     : https://prove2.me/submissions/02fd7774-b83a-49e0-a622-e37c8f1ccd0b

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Theorems.hex_2e.hex_6c.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_abs_kernelHessianCoord_first_apply_le
import Theorems.hex_27.hex_52.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_abs_kernelHessianCoord_second_apply_le

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) {d : ℕ}
    (x h : Point d) (hx : x ≠ 0) (i : Fin d) :
    |kernelHessianCoord r theta x i h| ≤
      hessianCoordConstant r theta d * O3.lpNorm r x ^ (2 * theta - 2) * ‖h‖ := by
  have hfirst := abs_kernelHessianCoord_first_apply_le hr htheta x h hx i
  have hsecond := abs_kernelHessianCoord_second_apply_le hr htheta x h hx i
  rw [kernelHessianCoord, add_apply]
  calc
    |_ + _| ≤
        |((4 * theta * O3.Experimental.scalarJ r (x i)) •
          ((2 * theta / r - 1) * O3.lpPower r x ^ (2 * theta / r - 2)) •
            lpPowerFDeriv r x) h| +
        |((4 * theta * O3.lpPower r x ^ (2 * theta / r - 1)) •
          ((r - 1) * |x i| ^ (r - 2)) •
            (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ)) h| := abs_add_le _ _
    _ ≤ (4 * theta * |2 * theta / r - 1| * r * lpAmbientConstant r d) *
          O3.lpNorm r x ^ (2 * theta - 2) * ‖h‖ +
        (4 * theta * (r - 1)) * O3.lpNorm r x ^ (2 * theta - 2) * ‖h‖ :=
      add_le_add hfirst hsecond
    _ = hessianCoordConstant r theta d *
          O3.lpNorm r x ^ (2 * theta - 2) * ‖h‖ := by
      unfold hessianCoordConstant
      ring
end V7.Stage5AboveTwoLower.S5AHessianContinuity
