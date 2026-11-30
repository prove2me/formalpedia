-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.contDiff_one_kernelFDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:57:20.737057+00:00
-- url     : https://prove2.me/submissions/28093816-b624-493f-9958-44c9c40b4a9e

import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Theorems.hex_e4.hex_44.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuous_kernelFDerivDerivative
import Theorems.hex_94.hex_f5.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_kernelFDeriv

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    ContDiff ℝ 1 (kernelFDeriv (d := d) r theta) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨kernelFDerivDerivative r theta,
    continuous_kernelFDerivDerivative hr htheta htr,
    hasFDerivAt_kernelFDeriv hr htheta htr⟩
end V7.Stage5AboveTwoLower.S5AGlobalC2
