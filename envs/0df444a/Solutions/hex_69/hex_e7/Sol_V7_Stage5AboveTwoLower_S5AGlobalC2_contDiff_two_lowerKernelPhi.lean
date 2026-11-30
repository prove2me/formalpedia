-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.contDiff_two_lowerKernelPhi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:59:21.64884+00:00
-- url     : https://prove2.me/submissions/9cd14736-3f20-48ba-8176-f9f4d33925be

import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Theorems.hex_64.hex_a2.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_contDiff_one_kernelFDeriv
import Theorems.hex_cf.hex_f8.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_lowerKernelPhi


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    ContDiff ℝ 2 (lowerKernelPhi (d := d) r theta) := by
  have hsucc : ContDiff ℝ (1 + 1 : ℕ) (lowerKernelPhi (d := d) r theta) := by
    apply contDiff_succ_iff_hasFDerivAt.mpr
    exact ⟨kernelFDeriv r theta,
      contDiff_one_kernelFDeriv hr htheta htr,
      hasFDerivAt_lowerKernelPhi hr htheta htr⟩
  norm_num at hsucc ⊢
  exact hsucc
end V7.Stage5AboveTwoLower.S5AGlobalC2
