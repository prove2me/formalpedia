-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_lpPowerFDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:43:52.167405+00:00
-- url     : https://prove2.me/submissions/38e483c8-9089-4d5a-ab30-162f9fd4edbb

import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Theorems.hex_a7.hex_3d.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuous_powerDualityMap

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r : ℝ} (hr : 2 < r) {d : ℕ} :
    Continuous (lpPowerFDeriv (d := d) r) := by
  have hdual : Continuous
      (fun x : Point d ↦ pairingCLMCLM (O3.powerDualityMap r x)) :=
    (pairingCLMCLM (d := d)).continuous.comp (continuous_powerDualityMap hr)
  have hscaled := hdual.const_smul r
  change Continuous (r • fun x : Point d ↦ pairingCLM (O3.powerDualityMap r x))
  exact hscaled
end V7.Stage5AboveTwoLower.S5AGlobalC2
