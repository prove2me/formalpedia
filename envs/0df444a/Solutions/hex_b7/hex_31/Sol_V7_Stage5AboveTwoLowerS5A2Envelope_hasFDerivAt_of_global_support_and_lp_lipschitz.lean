-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.hasFDerivAt_of_global_support_and_lp_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:48:47.799181+00:00
-- url     : https://prove2.me/submissions/d8d795cd-bc3a-4cbb-b98b-d5c9041e197c

import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_84.hex_1e.Thm_O3_pairing_le_lpNorm_mul
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ed.hex_2e.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpAmbientConstant_nonneg
import Theorems.hex_5f.hex_dd.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_le_ambientConstant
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
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Asymptotics
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    {p L : ℝ} (hp : 1 < p) (hL : 0 ≤ L)
    (f : Point d → ℝ) (g : Point d → Point d)
    (hsupport : ∀ x y,
      f x + O3.pairing (g x) (y - x) ≤ f y)
    (hlip : ∀ x y,
      lpNorm (conjugateExponent p) (g x - g y) ≤
        L * lpNorm p (x - y)) (x : Point d) :
    HasFDerivAt f (pairingCLM (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  let C : ℝ := lpAmbientConstant p d
  let A : ℝ := L * C ^ (2 : ℕ)
  have hC : 0 ≤ C := lpAmbientConstant_nonneg _ _
  have hA : 0 ≤ A := mul_nonneg hL (sq_nonneg C)
  have hradius : 0 < c / (A + 1) := div_pos hc (by linarith)
  have hevent : ∀ᶠ h in nhds (0 : Point d), ‖h‖ < c / (A + 1) := by
    simpa only [dist_zero_right] using
      (Metric.eventually_nhds_iff_ball.2 ⟨c / (A + 1), hradius, by
        intro h hh
        simpa [Metric.mem_ball] using hh⟩)
  filter_upwards [hevent] with h hh
  let R : ℝ := f (x + h) - f x - pairingCLM (g x) h
  have hlower := hsupport x (x + h)
  have hupper := hsupport (x + h) x
  have hdiff : x - (x + h) = -h := by module
  have hsub : x + h - x = h := by module
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    rw [hsub] at hlower
    rw [pairingCLM_apply]
    linarith
  have hRupper : R ≤ O3.pairing (g (x + h) - g x) h := by
    dsimp [R]
    rw [hdiff] at hupper
    rw [pairingCLM_apply]
    simp only [O3.pairing, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib] at hupper ⊢
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hholder := O3.pairing_le_lpNorm_mul
    (O3.holderConjugate_conjugateExponent (by linarith : 1 < p)).symm
      (g (x + h) - g x) h
  have hsmooth := hlip (x + h) x
  rw [hsub] at hsmooth
  have hpambient : lpNorm p h ≤ C * ‖h‖ :=
    lpNorm_le_ambientConstant hp.le h
  have hrem : ‖R‖ ≤ A * ‖h‖ ^ (2 : ℕ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hRnonneg]
    have hpair : O3.pairing (g (x + h) - g x) h ≤
        L * lpNorm p h ^ (2 : ℕ) := by
      calc
        O3.pairing (g (x + h) - g x) h ≤
            lpNorm (conjugateExponent p) (g (x + h) - g x) * lpNorm p h :=
          hholder
        _ ≤ (L * lpNorm p h) * lpNorm p h := by
          gcongr
          exact O3.lpNorm_nonneg p h
        _ = L * lpNorm p h ^ (2 : ℕ) := by ring
    have hnormsq : lpNorm p h ^ (2 : ℕ) ≤ (C * ‖h‖) ^ (2 : ℕ) := by
      nlinarith [O3.lpNorm_nonneg p h]
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left hnormsq hL]
  change ‖R‖ ≤ c * ‖h‖
  calc
    ‖R‖ ≤ A * ‖h‖ ^ (2 : ℕ) := hrem
    _ ≤ c * ‖h‖ := by
      have hn : 0 ≤ ‖h‖ := norm_nonneg _
      have hsmall : A * ‖h‖ ≤ c := by
        have : (A + 1) * ‖h‖ < c := by
          simpa [mul_comm] using
            ((lt_div_iff₀ (by linarith : 0 < A + 1)).mp hh)
        nlinarith
      nlinarith
end V7.Stage5AboveTwoLowerS5A2Envelope
