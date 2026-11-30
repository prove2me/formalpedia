-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.hasFDerivAt_kernelGradientVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:47:22.795835+00:00
-- url     : https://prove2.me/submissions/fb1fa092-3ac5-4286-8ccf-1477143b9509

import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Theorems.hex_65.hex_d9.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_hasFDerivAt_kernelGradientVector_zero
import Theorems.hex_07.hex_25.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasFDerivAt_kernelGradientVector_of_ne_zero


set_option autoImplicit true
open scoped BigOperators
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ}
    (x : Point d) :
    HasFDerivAt (kernelGradientVector r theta)
      (kernelHessian r theta x) x := by
  by_cases hx : x = 0
  · subst x
    exact hasFDerivAt_kernelGradientVector_zero hr htheta htr
  · exact hasFDerivAt_kernelGradientVector_of_ne_zero hr x hx
end V7.Stage5AboveTwoLower.S5AGlobalC2
