-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.hasFDerivAt_kernelFDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:49:37.303353+00:00
-- url     : https://prove2.me/submissions/c5f12d13-9306-46f1-9125-a7d6dc1fd725

import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Theorems.hex_7b.hex_c6.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_kernelGradientVector


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ}
    (x : Point d) :
    HasFDerivAt (kernelFDeriv r theta)
      (kernelFDerivDerivative r theta x) x := by
  have hc := (pairingCLMCLM (d := d)).hasFDerivAt.comp x
    (hasFDerivAt_kernelGradientVector hr htheta htr x)
  rw [show kernelFDeriv (d := d) r theta =
      (pairingCLMCLM (d := d)) ∘ kernelGradientVector r theta by
    funext y
    exact pairingCLMCLM_apply _]
  change HasFDerivAt ((pairingCLMCLM (d := d)) ∘ kernelGradientVector r theta)
    ((pairingCLMCLM (d := d)).comp (kernelHessian r theta x)) x
  exact hc
end V7.Stage5AboveTwoLower.S5AGlobalC2
