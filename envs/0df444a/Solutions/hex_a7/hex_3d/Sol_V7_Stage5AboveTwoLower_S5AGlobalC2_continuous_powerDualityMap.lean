-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_powerDualityMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:42:07.395863+00:00
-- url     : https://prove2.me/submissions/27bb9c65-feb3-431e-9456-5e6f1fac331b

import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Theorems.hex_5a.hex_e3.Thm_O3_Experimental_continuous_scalarJ


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r : ℝ} (hr : 2 < r) {d : ℕ} :
    Continuous (O3.powerDualityMap (d := d) r) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : Point d ↦ O3.Experimental.scalarJ r (x i))
  exact (O3.Experimental.continuous_scalarJ hr).comp (continuous_apply i)
end V7.Stage5AboveTwoLower.S5AGlobalC2
