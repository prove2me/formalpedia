-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairSelectedGradient_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:52:07.075646+00:00
-- url     : https://prove2.me/submissions/ba0013de-8cc4-4576-9532-b50b3f9cb3e8

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Theorems.hex_15.hex_62.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairMpd_nonneg
import Theorems.hex_2f.hex_f1.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_selectedDisplacement_concrete_spec
import Theorems.hex_88.hex_ca.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_selectedDisplacement_scaled_unit
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_11.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_minimizer_kernel_gradient_lipschitz
import Theorems.hex_65.hex_b9.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repair_kernelGradient_cocoercive
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_c0.hex_2b.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_lowerKernelPhi_coordinateGradient
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_75.hex_83.Thm_V7_Stage5AboveTwoLower_S5ARepair_two_mul_repairTheta_lt_kernelR0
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
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hlip : IsOneLipschitz p ell) (x y : Point d) :
    lpNorm (conjugateExponent p)
        (selectedEnvelopeGradient (repairKernelBase p d) chi ell x -
          selectedEnvelopeGradient (repairKernelBase p d) chi ell y) ≤
      (repairMpd p d / chi) * lpNorm p (x - y) := by
  have hcoco : KernelCocoerciveOnUnit p (repairMpd p d)
      (repairKernelBase p d).gradPhi := by
    simpa [repairMpd, repairKernelBase] using
      (repair_kernelGradient_cocoercive hp hd)
  have h := minimizer_kernel_gradient_lipschitz (repairKernelBase p d)
    (by linarith : 1 < p) hchi (repairMpd_nonneg hp hd) ell hconv
    (lowerKernelPhi_coordinateGradient (two_lt_kernelR0 hp hd)
      (one_lt_repairTheta hp hd)
      (two_mul_repairTheta_lt_kernelR0 hp hd)) hcoco
    (selectedDisplacement_concrete_spec hp hd hchi ell hlip x).1
    (selectedDisplacement_concrete_spec hp hd hchi ell hlip y).1
    (selectedDisplacement_scaled_unit hp hd hchi ell hlip x)
    (selectedDisplacement_scaled_unit hp hd hchi ell hlip y)
  have hneg :
      selectedEnvelopeGradient (repairKernelBase p d) chi ell x -
        selectedEnvelopeGradient (repairKernelBase p d) chi ell y =
      -((repairKernelBase p d).gradPhi
          ((1 / chi) • selectedDisplacement (repairKernelBase p d) chi ell x) -
        (repairKernelBase p d).gradPhi
          ((1 / chi) • selectedDisplacement (repairKernelBase p d) chi ell y)) := by
    simp only [selectedEnvelopeGradient]
    module
  rw [hneg]
  let D : Point d :=
    (repairKernelBase p d).gradPhi
        ((1 / chi) • selectedDisplacement (repairKernelBase p d) chi ell x) -
      (repairKernelBase p d).gradPhi
        ((1 / chi) • selectedDisplacement (repairKernelBase p d) chi ell y)
  have hnormNeg : lpNorm (conjugateExponent p) (-D) =
      lpNorm (conjugateExponent p) D := by
    rw [show -D = (-1 : ℝ) • D by module]
    change O3.lpNorm (O3.conjugateExponent p) ((-1 : ℝ) • D) =
      O3.lpNorm (O3.conjugateExponent p) D
    rw [O3.Stage2RouteC.lpNorm_smul
      (O3.one_lt_conjugateExponent (by linarith : 1 < p)).le]
    norm_num
  change lpNorm (conjugateExponent p) (-D) ≤ _
  rw [hnormNeg]
  exact h
end V7.Stage5AboveTwoLowerS5A2Envelope
