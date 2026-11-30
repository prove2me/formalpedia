-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.kernelGradientVector_fderiv_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:50.741246+00:00
-- url     : https://prove2.me/submissions/60a828d2-aa35-41cf-8280-145524e6123f

import Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Theorems.hex_07.hex_25.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasFDerivAt_kernelGradientVector_of_ne_zero

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (x : Point d) (hx : x ≠ 0) :
    fderiv ℝ (kernelGradientVector r theta) x = kernelHessian r theta x :=
  (hasFDerivAt_kernelGradientVector_of_ne_zero hr x hx).fderiv
end V7.Stage5AboveTwoLower.S5ARepair
