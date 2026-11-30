-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AHessianContinuity.abs_lpPowerFDeriv_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:40:54.681616+00:00
-- url     : https://prove2.me/submissions/e8b829e3-0fa8-496f-a519-0a4912e75946

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Theorems.hex_35.hex_57.Thm_O3_abs_pairing_le_lpNorm_mul
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_5f.hex_dd.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_le_ambientConstant
import Theorems.hex_17.hex_7a.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_powerDualityMap
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
theorem _root_.solution {r : ℝ} (hr : 2 < r) {d : ℕ}
    (x h : Point d) :
    |lpPowerFDeriv r x h| ≤
      r * O3.lpNorm r x ^ (r - 1) * lpAmbientConstant r d * ‖h‖ := by
  have hp : r.HolderConjugate (O3.conjugateExponent r) :=
    O3.holderConjugate_conjugateExponent (by linarith : 1 < r)
  have hholder := O3.abs_pairing_le_lpNorm_mul hp.symm
    (O3.powerDualityMap r x) h
  have hdual := lpNorm_powerDualityMap (d := d) (by linarith : 1 < r) x
  have hamb := lpNorm_le_ambientConstant (d := d) (by linarith : 1 ≤ r) h
  rw [lpPowerFDeriv, smul_apply, pairingCLM_apply]
  change |r * O3.pairing (O3.powerDualityMap r x) h| ≤ _
  rw [abs_mul, abs_of_pos (by linarith : 0 < r)]
  rw [hdual] at hholder
  have hpow0 : 0 ≤ O3.lpNorm r x ^ (r - 1) := Real.rpow_nonneg
    (O3.lpNorm_nonneg r x) _
  calc
    r * |O3.pairing (O3.powerDualityMap r x) h| ≤
        r * (O3.lpNorm r x ^ (r - 1) * O3.lpNorm r h) := by gcongr
    _ ≤ r * (O3.lpNorm r x ^ (r - 1) *
        (lpAmbientConstant r d * ‖h‖)) := by gcongr
    _ = r * O3.lpNorm r x ^ (r - 1) * lpAmbientConstant r d * ‖h‖ := by ring
end V7.Stage5AboveTwoLower.S5AHessianContinuity
