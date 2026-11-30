-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.lowerKernelPhi_radial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:45:32.34762+00:00
-- url     : https://prove2.me/submissions/c5c5ff44-3466-46a0-af62-242a164aca2e

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_2c.hex_67.Thm_V7_Stage5AboveTwoLowerResume_lpNorm_le_lpNorm_of_exponent_le
import Theorems.hex_e5.hex_cd.Thm_V7_Stage5AboveTwoLowerResume_lowerKernelPhi_radial_of_lpNorm_le

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution {p r theta : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (htheta : 1 < theta) {d : ℕ} :
    ∀ u : Point d, 1 ≤ lpNorm p u →
      lpNorm p u < lowerKernelPhi r theta u := by
  exact lowerKernelPhi_radial_of_lpNorm_le (by linarith : r ≠ 0) htheta
    (fun u ↦ lpNorm_le_lpNorm_of_exponent_le hr hrp u)
end V7.Stage5AboveTwoLowerResume
