-- Prove2me | solution 1 for V7.Stage1E03.source_trial_certificate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:31:25.828594+00:00
-- url     : https://prove2.me/submissions/a5ec43f4-973a-4c61-b3a2-c1aedec13ebb

import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate
import Theorems.hex_cd.hex_35.Thm_V7_Stage1E03_fullShape_trace_exact
import Theorems.hex_46.hex_87.Thm_V7_Stage1E03_fullShape_guard_data
import Theorems.hex_8d.hex_c9.Thm_V7_Stage1E03_fullShape_outcome_exhaustive
import Theorems.hex_26.hex_76.Thm_V7_Stage1E03_fullShape_scale_lt
import Theorems.hex_ab.hex_f7.Thm_V7_Stage1E03_holds_imply_not_fails
import Theorems.hex_77.hex_77.Thm_V7_Stage1E03_fullShape_radius_lt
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
import Theorems.hex_38.hex_e9.Thm_V7_Stage1E03_fullShape_failure
import Theorems.hex_02.hex_b9.Thm_V7_Stage1E03_guardFails_of_not_checkHolds
import Theorems.hex_f0.hex_2c.Thm_V7_Stage1E03_legacyInstance_L
import Theorems.hex_c9.hex_b2.Thm_V7_Stage1E03_legacyInstance_eps
import Theorems.hex_47.hex_1a.Thm_V7_Stage1E03_legacyInstance_f
import Theorems.hex_97.hex_e6.Thm_V7_Stage1E03_legacyInstance_grad
import Theorems.hex_60.hex_bd.Thm_V7_Stage1E03_legacyInstance_oracle
import Theorems.hex_3f.hex_21.Thm_V7_Stage1E03_legacyInstance_radius
import Theorems.hex_a0.hex_28.Thm_V7_Stage1E03_legacyInstance_x0
import Theorems.hex_c6.hex_d4.Thm_V7_Stage1E03_not_guardFails_of_checkHolds
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
import Theorems.hex_df.hex_77.Thm_V7_Stage1E03_sourceEstimateState_eq_legacy
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
import Theorems.hex_42.hex_a1.Thm_V7_Stage1E03_sourceNewTrace_length
import Theorems.hex_a1.hex_c1.Thm_V7_Stage1E03_sourcePlannedTrace_length
import Theorems.hex_28.hex_4d.Thm_V7_Stage1E03_source_u_mem_preterminal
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
attribute [local simp] V7.Stage1E03.legacyInstance_L
attribute [local simp] V7.Stage1E03.legacyInstance_eps
attribute [local simp] V7.Stage1E03.legacyInstance_f
attribute [local simp] V7.Stage1E03.legacyInstance_grad
attribute [local simp] V7.Stage1E03.legacyInstance_oracle
attribute [local simp] V7.Stage1E03.legacyInstance_radius
attribute [local simp] V7.Stage1E03.legacyInstance_x0
attribute [local simp] V7.Stage1E03.ogmgStep_eq_source
attribute [local simp] V7.Stage1E03.phaseABudget_eq
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_length
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_zero
attribute [local simp] V7.Stage1E03.phaseATraceFrom_length
attribute [local simp] V7.Stage1E03.phaseATraceFrom_zero
attribute [local simp] V7.Stage1E03.sourceEstimateState_eq_legacy
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero
attribute [local simp] V7.Stage1E03.sourceNewTrace_length
attribute [local simp] V7.Stage1E03.sourcePlannedTrace_length



set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.certificatePropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M D : ℝ) (n : ℕ) (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (hn : 1 ≤ n) (hnEq : n = horizon eps M D)
    (hkappa : 1 ≤ M * D / eps)
    (hG : eps < lpNorm 2 (inst.oracle.gradient x0))
    (cached : CachedPair d)
    (hcached : cached.observation = inst.oracle.observe x0)
    (report : TrialReport d) (hshape : FullReportShape inst eps M n report) :
    TrialCertificate eps 2 M D inst.L inst.R cached inst.oracle report := by
  have htrace := fullShape_trace_exact inst eps M n report hshape
  have hdata := fullShape_guard_data inst eps M n cached hcached report hshape
  refine ⟨htrace, hdata, fullShape_outcome_exhaustive inst eps M n report,
    ?_, ?_, ?_⟩
  · intro terminal hout
    rcases hshape with hA | hI | hT | hS | hR
    · rcases hA with ⟨r, hr, g, hl, rest⟩; rw [hl.1] at hout; cases hout
    · rcases hI with ⟨g, hl, rest⟩; rw [hl.1] at hout; cases hout
    · rcases hT with ⟨g, hl, rest⟩; rw [hl.1] at hout; cases hout
    · rcases hS with ⟨on, hs, hon, htraceR, hguards, hpairs, hall, hnorm⟩
      have heq : on = terminal := by rw [hs] at hout; injection hout
      subst terminal
      have hmem : on ∈ report.trace := by
        rw [htraceR]
        rw [hon]
        apply List.mem_append_left
        exact source_u_mem_preterminal inst M n n hn (le_refl n)
      refine ⟨hmem, htrace on hmem, ?_, ?_⟩
      · exact holds_imply_not_fails inst eps M n cached hcached report
          (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨on, hs, hon, htraceR, hguards, hpairs, hall, hnorm⟩)))) hall
      · simpa only [show conjugateExponent 2 = 2 by
          norm_num [conjugateExponent, O3.conjugateExponent,
            Real.conjExponent]] using hnorm
    · rcases hR with ⟨on, hr, rest⟩; rw [hr] at hout; cases hout
  · intro failed hout
    have hl := fullShape_failure hshape hout
    have hmem : failed ∈ report.checkedGuards := by
      rcases List.getLast?_eq_some_iff.mp hl.2.1 with ⟨front, hfront⟩
      rw [hfront]
      simp
    refine ⟨hmem, hl.2.1, ?_, ?_,
      fullShape_scale_lt inst eps M n heps hM hG report hshape failed hout⟩
    · intro check hcheck
      have hmemAll : check ∈ report.checkedGuards :=
        List.dropLast_subset _ hcheck
      exact not_guardFails_of_checkHolds 2 M inst.oracle check
        (hdata.2 check hmemAll).2.2.1 (hdata.2 check hmemAll).2.2.2
        (hl.2.2.1 check hcheck)
    · exact guardFails_of_not_checkHolds 2 M inst.oracle failed
        (hdata.2 failed hmem).2.2.1 (hdata.2 failed hmem).2.2.2 hl.2.2.2
  · intro terminal hout
    rcases hshape with hA | hI | hT | hS | hR
    · rcases hA with ⟨r, hr, g, hl, rest⟩; rw [hl.1] at hout; cases hout
    · rcases hI with ⟨g, hl, rest⟩; rw [hl.1] at hout; cases hout
    · rcases hT with ⟨g, hl, rest⟩; rw [hl.1] at hout; cases hout
    · rcases hS with ⟨on, hs, rest⟩; rw [hs] at hout; cases hout
    · rcases hR with ⟨on, hr, hon, htraceR, hguards, hpairs, hall, hnorm⟩
      have heq : on = terminal := by rw [hr] at hout; injection hout
      subst terminal
      have hmem : on ∈ report.trace := by
        rw [htraceR]
        rw [hon]
        apply List.mem_append_left
        exact source_u_mem_preterminal inst M n n hn (le_refl n)
      refine ⟨hmem, htrace on hmem, ?_, ?_, ?_⟩
      · exact holds_imply_not_fails inst eps M n cached hcached report
          (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨on, hr, hon, htraceR, hguards, hpairs, hall, hnorm⟩)))) hall
      · simpa only [show conjugateExponent 2 = 2 by
          norm_num [conjugateExponent, O3.conjugateExponent,
            Real.conjExponent]] using hnorm
      · exact fullShape_radius_lt inst eps M D n heps hM hD hn hnEq hkappa
          hG report (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨on, hr, hon, htraceR, hguards, hpairs, hall, hnorm⟩)))) on hr
end V7.Stage1E03
