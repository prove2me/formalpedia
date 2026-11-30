-- Prove2me | solution 1 for V7.Stage1E03.horizon_gradient_budget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:26:22.472458+00:00
-- url     : https://prove2.me/submissions/cb497def-2808-460d-9b98-cdb480c4d366

import Definitions.hex_86.hex_d9.Def_V7_Proofs_Euclidean
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Theorems.hex_d2.hex_4a.Thm_V7_Stage1E03_horizon_real_ge
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
import Theorems.hex_78.hex_d5.Thm_O3_ogmgExecutionTrace_length
import Theorems.hex_34.hex_a7.Thm_O3_ogmgFunctionValue_zero
import Theorems.hex_bc.hex_d5.Thm_O3_ogmgGradient_eq
import Theorems.hex_ba.hex_f5.Thm_O3_ogmgInterpolationCheck_kind
import Theorems.hex_69.hex_c2.Thm_O3_ogmgObservation_gradient
import Theorems.hex_af.hex_93.Thm_O3_ogmgObservation_point
import Theorems.hex_06.hex_c6.Thm_O3_ogmgObservation_value
import Theorems.hex_27.hex_fa.Thm_O3_ogmgPairTerm_self
import Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
import Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
import Theorems.hex_69.hex_da.Thm_O3_ogmgState_zero_previousV
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanA_succ
attribute [local simp] O3.euclideanA_zero
attribute [local simp] O3.euclideanEstimateState_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.ogmgAllInterpolationChecks_length
attribute [local simp] O3.ogmgExecutionTrace_length
attribute [local simp] O3.ogmgFunctionValue_zero
attribute [local simp] O3.ogmgGradient_eq
attribute [local simp] O3.ogmgInterpolationCheck_kind
attribute [local simp] O3.ogmgObservation_gradient
attribute [local simp] O3.ogmgObservation_point
attribute [local simp] O3.ogmgObservation_value
attribute [local simp] O3.ogmgPairTerm_self
attribute [local simp] O3.ogmgState_succ_previousV
attribute [local simp] O3.ogmgState_zero_current
attribute [local simp] O3.ogmgState_zero_previousV
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9ExecutionConfig_horizon
attribute [local simp] O3.stage9ExecutionConfig_theta
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9P_succ
attribute [local simp] O3.stage9P_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero



set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.e03PropDecidable
namespace V7.Stage1E03
theorem _root_.solution {eps M D : ℝ}
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (hkappa : 1 ≤ M * D / eps) :
    let n := horizon eps M D
    2 * Real.sqrt 2 * M * D /
        (((n : ℝ) + 1) * ((n : ℝ) + 1)) ≤ eps := by
  dsimp only
  let kappa := M * D / eps
  let n := horizon eps M D
  let s : ℝ := (n : ℝ) + 1
  have hk0 : 0 ≤ kappa := le_trans (by norm_num) hkappa
  have hs : 0 < s := by positivity
  have hs2 : 0 < s * s := mul_pos hs hs
  have hceil := horizon_real_ge eps M D
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrtk : 0 ≤ Real.sqrt kappa := Real.sqrt_nonneg _
  have hkSq : (Real.sqrt kappa) ^ 2 = kappa := Real.sq_sqrt hk0
  have hden : 4 * kappa ≤ s * s := by
    change 2 * Real.sqrt kappa ≤ (n : ℝ) at hceil
    dsimp only [s]
    nlinarith
  have hkdef : kappa = M * D / eps := rfl
  have hMD : 4 * M * D ≤ eps * (s * s) := by
    rw [hkdef] at hden
    have h := mul_le_mul_of_nonneg_left hden heps.le
    field_simp [ne_of_gt heps] at h
    nlinarith
  have hnum : 2 * Real.sqrt 2 * M * D ≤ eps * (s * s) := by
    have hMD0 : 0 ≤ M * D := mul_nonneg hM.le hD.le
    nlinarith
  exact (div_le_iff₀ hs2).2 (by
    simpa only [kappa, n, s] using hnum)
end V7.Stage1E03
