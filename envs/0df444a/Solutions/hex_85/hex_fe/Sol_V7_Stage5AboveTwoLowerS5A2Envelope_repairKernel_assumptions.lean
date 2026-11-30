-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_assumptions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:44:49.851973+00:00
-- url     : https://prove2.me/submissions/627a538e-12d8-4feb-8ad5-a2504ba39e8b

import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Theorems.hex_3a.hex_81.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairMpd_pos
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_48.hex_11.Thm_V7_Stage5AboveTwoLowerResume_localSmoothingValue_bounds_lowerKernelPhi
import Theorems.hex_7e.hex_87.Thm_V7_Stage5AboveTwoLowerResume_lowerKernelPhi_radial
import Theorems.hex_c2.hex_58.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lowerKernelPhi_convex
import Theorems.hex_3d.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_coordinateGradient
import Theorems.hex_b0.hex_3e.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_exactPairLocality
import Theorems.hex_b7.hex_4f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_phi_signed_invariant
import Theorems.hex_57.hex_f4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_smooth
import Theorems.hex_40.hex_2a.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_smooth_value_signed_equivariant
import Theorems.hex_92.hex_31.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_value_realization
import Theorems.hex_7c.hex_a4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repair_kernelHessian_unit_bound
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_69.hex_e7.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_contDiff_two_lowerKernelPhi
import Theorems.hex_7b.hex_c6.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_kernelGradientVector
import Theorems.hex_be.hex_32.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_kernelGradientVector_zero
import Theorems.hex_c0.hex_2b.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_lowerKernelPhi_coordinateGradient
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_a7.hex_a4.Thm_V7_Stage5AboveTwoLower_S5ARepair_repairTheta_lt_101_div_100
import Theorems.hex_75.hex_83.Thm_V7_Stage5AboveTwoLower_S5ARepair_two_mul_repairTheta_lt_kernelR0
import Theorems.hex_1d.hex_91.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_nonneg
import Theorems.hex_4f.hex_19.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_zero
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0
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
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    SmoothingKernelAssumptions (repairKernel p d) := by
  let r := kernelR0 p d
  let theta := repairTheta p d
  have hr : 2 < r := two_lt_kernelR0 hp hd
  have hrp : r ≤ p := min_le_left _ _
  have ht : 1 < theta := one_lt_repairTheta hp hd
  have htUpper : theta < 5 / 4 :=
    (repairTheta_lt_101_div_100 hp hd).trans (by norm_num)
  have htr : 2 * theta < r := two_mul_repairTheta_lt_kernelR0 hp hd
  refine ⟨repairMpd_pos hp hd,
    lowerKernelPhi_convex (by linarith : 1 ≤ r) ht,
    contDiff_two_lowerKernelPhi hr ht htr,
    lowerKernelPhi_coordinateGradient hr ht htr,
    fun x ↦ hasFDerivAt_kernelGradientVector hr ht htr x,
    lowerKernelPhi_nonneg,
    lowerKernelPhi_zero (by linarith) (by linarith),
    kernelGradientVector_zero hr ht htr,
    ?_, ?_, repairKernel_phi_signed_invariant hp hd,
    repairKernel_value_realization, ?_,
    repairKernel_exactPairLocality hp hd,
    repairKernel_smooth_value_signed_equivariant hp hd⟩
  · intro x hx
    have hb := lowerKernelPhi_radial (by linarith : 1 ≤ r) hrp ht x (by rw [hx])
    simpa [repairKernel] using hb
  · intro x e hx
    simpa [repairKernel, repairMpd] using
      (repair_kernelHessian_unit_bound hp hd x e hx)
  · intro chi hchi ell hconv hlip
    refine ⟨repairKernel_coordinateGradient hp hd chi hchi ell hconv hlip,
      ?_, repairKernel_smooth hp hd chi hchi ell hconv hlip⟩
    intro x
    simpa [repairKernel, repairSelectedOracle] using
      (localSmoothingValue_bounds_lowerKernelPhi
        (repairKernelBase p d) hr hrp ht htr hchi rfl ell hlip x)
end V7.Stage5AboveTwoLowerS5A2Envelope
