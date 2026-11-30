-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_kernelHessian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:52:02.393303+00:00
-- url     : https://prove2.me/submissions/e086db85-eb30-48c5-b6ce-8ad11ce4b01e

import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Theorems.hex_de.hex_87.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuousAt_kernelHessian_of_ne_zero
import Theorems.hex_af.hex_5b.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_continuousAt_kernelHessian_zero


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    Continuous (kernelHessian (d := d) r theta) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact continuousAt_kernelHessian_zero hr htheta htr
  · exact continuousAt_kernelHessian_of_ne_zero hr x hx
end V7.Stage5AboveTwoLower.S5AGlobalC2
