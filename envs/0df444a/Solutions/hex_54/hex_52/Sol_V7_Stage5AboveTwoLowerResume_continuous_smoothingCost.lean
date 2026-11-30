-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.continuous_smoothingCost
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:46:07.871909+00:00
-- url     : https://prove2.me/submissions/03cf10c9-b201-4f56-93cc-4f7dface60bc

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_26.hex_e6.Thm_V7_Stage5AboveTwoLowerResume_continuous_of_isOneLipschitz

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution (kernel : SmoothingKernelData p d)
    {chi : ℝ} {ell : Point d → ℝ} (hp : 1 ≤ p)
    (hlip : IsOneLipschitz p ell) (hphi : Continuous kernel.phi)
    (x : Point d) : Continuous (smoothingCost kernel chi ell x) := by
  unfold smoothingCost
  exact ((continuous_of_isOneLipschitz hp hlip).comp
      (continuous_const.add continuous_id)).add
    (continuous_const.mul
      (hphi.comp (continuous_const_smul (1 / chi))))
end V7.Stage5AboveTwoLowerResume
