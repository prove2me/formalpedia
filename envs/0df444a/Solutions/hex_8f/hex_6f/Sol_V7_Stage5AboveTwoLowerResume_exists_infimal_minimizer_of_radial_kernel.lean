-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.exists_infimal_minimizer_of_radial_kernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:48:31.276633+00:00
-- url     : https://prove2.me/submissions/b9f8423a-2faa-497a-ac8d-b1ad5b2009c2

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_54.hex_52.Thm_V7_Stage5AboveTwoLowerResume_continuous_smoothingCost
import Theorems.hex_c6.hex_a6.Thm_V7_Stage5AboveTwoLowerResume_exists_infimal_minimizer_of_closed_ball_barrier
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
    (kernel : SmoothingKernelData p d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (x : Point d)
    (hp : 1 ≤ p) (hlip : IsOneLipschitz p ell)
    (hphi : Continuous kernel.phi) (hphi0 : kernel.phi 0 = 0)
    (hradial : ∀ u : Point d, 1 ≤ lpNorm p u →
      lpNorm p u < kernel.phi u) :
    ∃ v : Point d,
      IsInfimalMinimizer kernel chi ell x v ∧ lpNorm p v < chi := by
  apply exists_infimal_minimizer_of_closed_ball_barrier kernel hchi ell x hp
    (continuous_smoothingCost kernel hp hlip hphi x)
  intro v hv
  have hscale : lpNorm p ((1 / chi) • v) = lpNorm p v / chi := by
    change O3.lpNorm p ((1 / chi) • v) = O3.lpNorm p v / chi
    rw [O3.Stage2RouteC.lpNorm_smul hp, abs_of_pos (one_div_pos.mpr hchi)]
    ring
  have hone : 1 ≤ lpNorm p ((1 / chi) • v) := by
    rw [hscale, le_div_iff₀ hchi]
    simpa using hv
  have hkernel := hradial ((1 / chi) • v) hone
  have hkernelScaled : lpNorm p v < chi * kernel.phi ((1 / chi) • v) := by
    have := mul_lt_mul_of_pos_left hkernel hchi
    rw [hscale] at this
    rw [show lpNorm p v = chi * (lpNorm p v / chi) by
      field_simp [hchi.ne']]
    exact this
  have hell := hlip (x + v) x
  have hellLower : ell x - lpNorm p v ≤ ell (x + v) := by
    rw [show x + v - x = v by abel] at hell
    linarith [neg_le_of_abs_le hell]
  simp only [smoothingCost, add_zero, hphi0, smul_zero, mul_zero, add_zero]
  nlinarith
end V7.Stage5AboveTwoLowerResume
