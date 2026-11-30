-- Prove2me | solution 1 for V7.aboveLowerBaseGradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:07:03.340168+00:00
-- url     : https://prove2.me/submissions/ed520783-0713-445b-8fe7-2c377aca1874

import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_84.hex_1e.Thm_O3_pairing_le_lpNorm_mul
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_f6.hex_5c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lower_gap_constant_identity
import Theorems.hex_d7.hex_57.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_add_le
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_5f.hex_2b.Thm_V7_aboveLowerOutsideGradient
import Theorems.hex_d6.hex_15.Thm_V7_aboveLowerQueryGap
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
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
namespace _root_.V7
theorem _root_.solution : AboveLowerBaseGradientStatement := by
  intro p hp d T data hassum t ht
  have hgapPack := V7.aboveLowerQueryGap p hp d T data hassum
  have houtPack := V7.aboveLowerOutsideGradient p hp d T data hassum
  rcases hassum with ⟨hcompletion, hobjectiveConvex, hobjectiveGradient⟩
  let base := data.toLowerCompletionData
  rcases hcompletion with
    ⟨hp', hd, hT, hTd, hx0, hkernel, hDelta, hdelta, hchi, hbeta,
      hqueries, hsteps, hcompletedValue, hcompletedGradient⟩
  have hpOne : 1 ≤ p := by linarith
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hDeltaPos : 0 < base.Delta := by rw [hDelta]; positivity
  have hDeltaLe : base.Delta ≤ 1 := by
    rw [hDelta]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hT)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith : 0 ≤ p))
  have hdeltaPos : 0 < base.delta := by rw [hdelta]; positivity
  have hchiPos : 0 < base.chi := by rw [hchi]; positivity
  have hbetaPos : 0 < base.beta := by rw [hbeta]; exact div_pos hchiPos hkernel.1
  let K : ℝ := 1 /
    (128 * base.kernel.Mpd * (T : ℝ) ^ (1 + 2 / p))
  have hconst16 := lower_gap_constant_identity (p := p) (T := T)
    (M := base.kernel.Mpd) (Delta := base.Delta) (chi := base.chi)
    (delta := base.delta) (beta := base.beta) (by linarith : 0 < p)
    hT hkernel.1 hDelta hdelta hchi hbeta
  have hK8 : 8 * K = base.beta * base.Delta / 4 := by
    dsimp [K]
    rw [hconst16]
    ring
  by_cases hq : lpNorm p (base.queries t) < 4
  · obtain ⟨minimizer, hmin, hqueryGap⟩ := hgapPack.2
    have hminRadius : lpNorm p minimizer < 4 := houtPack.2 minimizer hmin
    have hdistance : lpNorm p (base.queries t - minimizer) < 8 := by
      have htri := lpNorm_add_le hpOne (base.queries t) (-minimizer)
      have hneg : lpNorm p (-minimizer) = lpNorm p minimizer := by
        exact O3.lpNorm_neg p minimizer
      rw [hneg] at htri
      have hsub : base.queries t + -minimizer = base.queries t - minimizer := by module
      rw [hsub] at htri
      linarith
    have hfirst := O3.Stage3Anchor.firstOrderConvex_of_coordinateGradient
      hobjectiveConvex hobjectiveGradient (base.queries t) minimizer
    have hgapPair : data.completedOracle.value (base.queries t) -
        data.completedOracle.value minimizer ≤
      O3.pairing (data.completedOracle.gradient (base.queries t))
        (base.queries t - minimizer) := by
      simp only [O3.pairing, Pi.sub_apply, mul_sub,
        Finset.sum_sub_distrib] at hfirst ⊢
      linarith
    have hholder := O3.pairing_le_lpNorm_mul
      (O3.holderConjugate_conjugateExponent (by linarith : 1 < p)).symm
      (data.completedOracle.gradient (base.queries t))
      (base.queries t - minimizer)
    have hGnonneg := O3.lpNorm_nonneg (conjugateExponent p)
      (data.completedOracle.gradient (base.queries t))
    have hgap16 := hqueryGap t ht
    have hupper8 : data.completedOracle.value (base.queries t) -
        data.completedOracle.value minimizer ≤
      8 * lpNorm (conjugateExponent p)
        (data.completedOracle.gradient (base.queries t)) := by
      calc
        _ ≤ O3.pairing (data.completedOracle.gradient (base.queries t))
            (base.queries t - minimizer) := hgapPair
        _ ≤ lpNorm (conjugateExponent p)
            (data.completedOracle.gradient (base.queries t)) *
              lpNorm p (base.queries t - minimizer) := hholder
        _ ≤ 8 * lpNorm (conjugateExponent p)
            (data.completedOracle.gradient (base.queries t)) := by nlinarith
    change K ≤ lpNorm (conjugateExponent p)
      (data.completedOracle.gradient (base.queries t))
    have hgapK : 8 * K ≤
        data.completedOracle.value (base.queries t) -
          data.completedOracle.value minimizer := by
      calc
        8 * K = 1 / (16 * base.kernel.Mpd *
            (T : ℝ) ^ (1 + 2 / p)) := hK8.trans hconst16
        _ ≤ _ := hgap16
    nlinarith
  · have hqOutside : 4 ≤ lpNorm p (base.queries t) := le_of_not_gt hq
    have hfull := (houtPack.1 (base.queries t) hqOutside).2
    change K ≤ lpNorm (conjugateExponent p)
      (data.completedOracle.gradient (base.queries t))
    rw [hfull]
    nlinarith [hK8, mul_le_mul_of_nonneg_left hDeltaLe hbetaPos.le]
end _root_.V7
end V7.Stage5AboveTwoLowerS5A2Envelope
