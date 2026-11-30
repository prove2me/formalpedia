-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.localSmoothingValue_bounds_lowerKernelPhi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:02:44.325639+00:00
-- url     : https://prove2.me/submissions/729379f4-bd60-47b3-9ae7-7897277c2444

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_11.hex_51.Thm_V7_Stage5AboveTwoLowerResume_exists_infimal_minimizer_lowerKernelPhi
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_1d.hex_28.Thm_V7_Stage5AboveTwoLower_S5ARepair_localSmoothingValue_eq_of_minimizer
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_1d.hex_91.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_nonneg
import Theorems.hex_4f.hex_19.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_zero
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution
    (kernel : SmoothingKernelData p d) {r theta chi : ℝ}
    (hr : 2 < r) (hrp : r ≤ p) (htheta : 1 < theta)
    (htr : 2 * theta < r) (hchi : 0 < chi)
    (hkernelPhi : kernel.phi = lowerKernelPhi r theta)
    (ell : Point d → ℝ) (hlip : IsOneLipschitz p ell) (x : Point d) :
    ell x - chi ≤ localSmoothingValue kernel chi ell x ∧
      localSmoothingValue kernel chi ell x ≤ ell x := by
  obtain ⟨v, hvmin, hvInterior⟩ :=
    exists_infimal_minimizer_lowerKernelPhi kernel hr hrp htheta htr hchi
      hkernelPhi ell hlip x
  rw [localSmoothingValue_eq_of_minimizer kernel chi ell x v hvmin]
  have hell := hlip (x + v) x
  have hellLower : ell x - lpNorm p v ≤ ell (x + v) := by
    rw [show x + v - x = v by abel] at hell
    linarith [neg_le_of_abs_le hell]
  have hphiNonneg : 0 ≤ kernel.phi ((1 / chi) • v) := by
    rw [hkernelPhi]
    exact lowerKernelPhi_nonneg _
  have hlower : ell x - chi ≤ smoothingCost kernel chi ell x v := by
    unfold smoothingCost
    nlinarith [mul_nonneg hchi.le hphiNonneg]
  have hphi0 : kernel.phi 0 = 0 := by
    rw [hkernelPhi]
    exact lowerKernelPhi_zero (by linarith : 0 < r) (by linarith : 0 < theta)
  have hupper := hvmin 0
  simp only [smoothingCost, add_zero, smul_zero, hphi0, mul_zero, add_zero] at hupper
  exact ⟨hlower, hupper⟩
end V7.Stage5AboveTwoLowerResume
