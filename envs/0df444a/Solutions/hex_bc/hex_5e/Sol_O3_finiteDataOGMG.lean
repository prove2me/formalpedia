-- Prove2me | solution 1 for O3.finiteDataOGMG
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:53:26.337875+00:00
-- url     : https://prove2.me/submissions/5207ce89-72ca-4ad1-bb25-4744a8c8173f

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Theorems.hex_2f.hex_34.Thm_O3_stage9InterpolationCheck_iff_actualI_nonneg
import Theorems.hex_dd.hex_30.Thm_O3_stage9ActualPsi_terminal_nonneg
import Theorems.hex_bf.hex_c9.Thm_O3_stage9Actual_certificate_identity
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
import Theorems.hex_f1.hex_a0.Thm_O3_ogmgAllInterpolationGuardsHold_iff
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
import Theorems.hex_35.hex_2f.Thm_O3_stage9Delta_nonneg
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_3f.hex_ba.Thm_O3_stage9Kappa_nonneg
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_c8.hex_41.Thm_O3_stage9Theta_pos
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_d4.hex_ee.Thm_O3_stage9Theta_zero_lower
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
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
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution : FiniteDataOGMGStatement := by
  intro d oracle U M fstar n hM hn
  dsimp only
  intro hall hterminal hlower
  let cfg := stage9ExecutionConfig n oracle M U
  have hcfg : cfg.horizon = n := rfl
  have hMne : M ≠ 0 := ne_of_gt hM
  have hidentity := stage9Actual_certificate_identity n hn oracle M U fstar hMne
  have hall' := (ogmgAllInterpolationGuardsHold_iff cfg).mp hall
  have hfirst : 0 ≤ ∑ i ∈ Finset.range n,
      stage9Kappa n (i + 1) * stage9ActualI cfg fstar i (i + 1) := by
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg (stage9Kappa_nonneg n (i + 1))
    have hii : i < n := Finset.mem_range.mp hi
    let ii : Fin (cfg.horizon + 1) := ⟨i, by rw [hcfg]; omega⟩
    let is : Fin (cfg.horizon + 1) := ⟨i + 1, by rw [hcfg]; omega⟩
    exact (stage9InterpolationCheck_iff_actualI_nonneg cfg fstar hMne
      ii is).mp (hall' ii is)
  have hsecond : 0 ≤ ∑ i ∈ Finset.range n,
      Stage9Certificate.ogmgDelta (stage9Kappa n) i *
        stage9ActualI cfg fstar n i := by
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · have hd : 0 ≤ stage9Delta n i :=
        stage9Delta_nonneg (Finset.mem_range.mp hi)
      simpa only [stage9Delta, Stage9Certificate.ogmgDelta] using hd
    have hii : i < n := Finset.mem_range.mp hi
    let nn : Fin (cfg.horizon + 1) := ⟨n, by rw [hcfg]; omega⟩
    let ii : Fin (cfg.horizon + 1) := ⟨i, by rw [hcfg]; omega⟩
    exact (stage9InterpolationCheck_iff_actualI_nonneg cfg fstar hMne
      nn ii).mp (hall' nn ii)
  have hpsi := stage9ActualPsi_terminal_nonneg cfg fstar hM hterminal hlower
  rw [hcfg] at hpsi
  have hrhs : 0 ≤ Stage9Certificate.ogmgCertificateRhs n (stage9Kappa n)
      (stage9ActualPsi cfg fstar) (ogmgPairTerm cfg) := by
    have hfirst' : 0 ≤ ∑ i ∈ Finset.range n,
        stage9Kappa n (i + 1) *
          Stage9Certificate.ogmgI (stage9ActualPsi cfg fstar)
            (ogmgPairTerm cfg) i (i + 1) := by
      simpa only [stage9ActualI] using hfirst
    have hsecond' : 0 ≤ ∑ i ∈ Finset.range n,
        Stage9Certificate.ogmgDelta (stage9Kappa n) i *
          Stage9Certificate.ogmgI (stage9ActualPsi cfg fstar)
            (ogmgPairTerm cfg) n i := by
      simpa only [stage9ActualI] using hsecond
    unfold Stage9Certificate.ogmgCertificateRhs
    exact add_nonneg (add_nonneg hfirst' hsecond') hpsi
  have hraw : 0 ≤ ogmgFunctionValue cfg 0 - fstar -
      (stage9Theta n 0) ^ 2 / (2 * M) * ogmgGradientSq cfg n := by
    dsimp only at hidentity
    rw [hidentity]
    exact hrhs
  constructor
  · have htheta : 0 < (stage9Theta n 0) ^ (2 : ℕ) := sq_pos_of_pos (stage9Theta_pos n 0)
    have hraw' : 0 ≤ ogmgFunctionValue (stage9ExecutionConfig n oracle M U) 0 - fstar -
        (stage9Theta n 0) ^ 2 / (2 * M) *
          (lpNorm 2 (ogmgGradient (stage9ExecutionConfig n oracle M U) n)) ^ (2 : ℕ) := by
      simpa [cfg, ogmgGradientSq] using hraw
    apply (le_div_iff₀ htheta).2
    field_simp [hMne] at hraw'
    nlinarith
  · exact stage9Theta_zero_lower hn
end O3
