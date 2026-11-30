-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.exists_infimal_minimizer_lowerKernelPhi_with_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:02:41.940976+00:00
-- url     : https://prove2.me/submissions/5379376a-7a7d-49a8-ad30-42e9e58c8c10

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_2e.hex_f2.Thm_V7_Stage5AboveTwoLowerResume_lowerKernelPhi_dominates_outer_quarter
import Theorems.hex_11.hex_51.Thm_V7_Stage5AboveTwoLowerResume_exists_infimal_minimizer_lowerKernelPhi
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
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
    (hthetaUpper : theta < 5 / 4) (htr : 2 * theta < r)
    (hchi : 0 < chi) (hkernelPhi : kernel.phi = lowerKernelPhi r theta)
    (ell : Point d → ℝ) (hlip : IsOneLipschitz p ell) (x : Point d) :
    ∃ v : Point d,
      IsInfimalMinimizer kernel chi ell x v ∧
        lpNorm p v ≤ chi - chi / 4 := by
  obtain ⟨v, hvmin, hvInterior⟩ :=
    exists_infimal_minimizer_lowerKernelPhi kernel hr hrp htheta htr hchi
      hkernelPhi ell hlip x
  refine ⟨v, hvmin, ?_⟩
  by_contra hmargin
  have hvLower : 3 * chi / 4 < lpNorm p v := by
    have : chi - chi / 4 < lpNorm p v := lt_of_not_ge hmargin
    linarith
  have hp : 1 ≤ p := by linarith
  have hscale : lpNorm p ((1 / chi) • v) = lpNorm p v / chi := by
    change O3.lpNorm p ((1 / chi) • v) = O3.lpNorm p v / chi
    rw [O3.Stage2RouteC.lpNorm_smul hp, abs_of_pos (one_div_pos.mpr hchi)]
    ring
  have huLower : 3 / 4 < lpNorm p ((1 / chi) • v) := by
    rw [hscale, lt_div_iff₀ hchi]
    nlinarith
  have huUpper : lpNorm p ((1 / chi) • v) ≤ 1 := by
    rw [hscale, div_le_one hchi]
    exact hvInterior.le
  have hkernel : lpNorm p ((1 / chi) • v) <
      kernel.phi ((1 / chi) • v) := by
    rw [hkernelPhi]
    exact lowerKernelPhi_dominates_outer_quarter (by linarith : 1 ≤ r)
      hrp htheta hthetaUpper _ huLower huUpper
  have hkernelScaled : lpNorm p v <
      chi * kernel.phi ((1 / chi) • v) := by
    have hs := mul_lt_mul_of_pos_left hkernel hchi
    rw [hscale] at hs
    rw [show lpNorm p v = chi * (lpNorm p v / chi) by
      field_simp [hchi.ne']]
    exact hs
  have hell := hlip (x + v) x
  have hellLower : ell x - lpNorm p v ≤ ell (x + v) := by
    rw [show x + v - x = v by abel] at hell
    linarith [neg_le_of_abs_le hell]
  have hphi0 : kernel.phi 0 = 0 := by
    rw [hkernelPhi]
    exact lowerKernelPhi_zero (by linarith : 0 < r) (by linarith : 0 < theta)
  have hstrict : smoothingCost kernel chi ell x 0 <
      smoothingCost kernel chi ell x v := by
    simp only [smoothingCost, add_zero, hphi0, smul_zero, mul_zero, add_zero]
    nlinarith
  exact (not_lt_of_ge (hvmin 0)) hstrict
end V7.Stage5AboveTwoLowerResume
