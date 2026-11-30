-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.knownParameterAboveTwoUpper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:05:37.685421+00:00
-- url     : https://prove2.me/submissions/4585fadd-889f-48cb-8685-f271042919fb

import Definitions.hex_66.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5F_UpperTrial
import Definitions.hex_50.hex_72.Def_V7_Proofs_Stage5AboveTwoLowerS5F_UpperTheorem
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
import Theorems.hex_f0.hex_2c.Thm_V7_Stage1E03_legacyInstance_L
import Theorems.hex_c9.hex_b2.Thm_V7_Stage1E03_legacyInstance_eps
import Theorems.hex_47.hex_1a.Thm_V7_Stage1E03_legacyInstance_f
import Theorems.hex_97.hex_e6.Thm_V7_Stage1E03_legacyInstance_grad
import Theorems.hex_60.hex_bd.Thm_V7_Stage1E03_legacyInstance_oracle
import Theorems.hex_3f.hex_21.Thm_V7_Stage1E03_legacyInstance_radius
import Theorems.hex_a0.hex_28.Thm_V7_Stage1E03_legacyInstance_x0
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
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_58.hex_ab.Thm_V7_Stage4AboveTwoFinalTrial_alpha_row
import Theorems.hex_39.hex_77.Thm_V7_Stage4AboveTwoFinalTrial_coeffB_zero
import Theorems.hex_5e.hex_23.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_zero
import Theorems.hex_b3.hex_fb.Thm_V7_Stage4AboveTwoFinalTrial_dualQ_zero
import Theorems.hex_4d.hex_61.Thm_V7_Stage4AboveTwoFinalTrial_dualR_zero
import Theorems.hex_c6.hex_70.Thm_V7_Stage4AboveTwoFinalTrial_increment_at
import Theorems.hex_11.hex_4f.Thm_V7_Stage4AboveTwoFinalTrial_increment_of_lt
import Theorems.hex_2a.hex_89.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoObs_zero
import Theorems.hex_d0.hex_87.Thm_V7_Stage4AboveTwoFinalTrial_primalState_zero
import Theorems.hex_42.hex_ef.Thm_V7_Stage4AboveTwoFinalTrial_trialConstant_pos
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
import Theorems.hex_91.hex_b1.Thm_V7_Stage5AboveTwoLowerS5F_chargedTrace_generated
import Theorems.hex_3b.hex_48.Thm_V7_Stage5AboveTwoLowerS5F_chargedTrial_output_spec
import Theorems.hex_d3.hex_bb.Thm_V7_Stage5AboveTwoLowerS5F_explicit_aboveLocalTrial
import Theorems.hex_92.hex_82.Thm_V7_Stage5AboveTwoLowerS5F_initial_gradient_le_LR
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_9a.hex_71.Thm_V7_Stage5AboveTwoLowerS5F_runFuel_suffix
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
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
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.alpha_row
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffB_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffC_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualQ_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualR_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.phaseTwoObs_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.primalState_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_of_lt
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_succ
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_zero


section
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5F
open V7.Stage4AboveTwoFinalTrial
private theorem singleton_charged_run (algorithm : DeterministicExactPairAlgorithm d)
    (x0 : Point d) (oracle : PairOracle d) :
    ChargedKnownParameterRun algorithm x0 oracle [oracle.observe x0] := by
  refine ⟨?_, ?_, by simp, by simp [O3.PairOracle.observe]⟩
  · intro t ht
    have ht0 : t = 0 := by simpa using ht
    subst t
    simp [O3.PairOracle.observe]
  · intro obs hobs
    simp only [List.mem_singleton] at hobs
    subst obs
    rfl
private theorem output_guarantee (trial : LocalTrial d) (p M D eps : ℝ)
    (x0 : Point d) (oracle : PairOracle d) (trace : List (Observation d))
    (hexact : TraceExact oracle trace)
    (hsmall : ∃ obs ∈ trace,
      lpNorm (conjugateExponent p) obs.gradient ≤ eps) :
    let algorithm := chargedTrialAlgorithm p trial M D eps
    let xhat := algorithm.output x0 trace
    WasQueried trace xhat ∧
      lpNorm (conjugateExponent p) (oracle.gradient xhat) ≤ eps := by
  dsimp only
  obtain ⟨obs, hmem, hout, hgrad⟩ :=
    chargedTrial_output_spec trial M D x0 trace hsmall
  refine ⟨⟨obs, hmem, hout.symm⟩, ?_⟩
  have hobs := hexact obs hmem
  have hgradient : oracle.gradient obs.point = obs.gradient := by
    simpa [O3.PairOracle.observe] using
      (congrArg O3.Observation.gradient hobs).symm
  rw [hout]
  simpa [hgradient] using hgrad
end V7.Stage5AboveTwoLowerS5F
namespace V7
end V7
end

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open V7.Stage4AboveTwoFinalTrial
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution : KnownParameterAboveTwoUpperStatement := by
  intro p hp
  refine ⟨trialConstant p + 1, by
    have := trialConstant_pos p hp
    linarith, ?_⟩
  intro d eps L R heps hL hR x0
  let nf := nF p eps L R
  let nd := nD p eps L R
  let trial := aboveLocalTrial p eps x0 nf nd
  let algorithm := chargedTrialAlgorithm p trial L R eps
  refine ⟨algorithm, ?_⟩
  intro inst hinstL hinstR
  let cached : CachedPair d := ⟨inst.oracle.observe x0⟩
  let G := lpNorm (conjugateExponent p) (inst.oracle.gradient x0)
  have hGLR : G ≤ L * R := by
    exact initial_gradient_le_LR inst hp hL hinstL hinstR
  by_cases hsmall0 : G ≤ eps
  · let trace := [inst.oracle.observe x0]
    refine ⟨trace, ?_⟩
    dsimp only
    have hrun : ChargedKnownParameterRun algorithm x0 inst.oracle trace :=
      singleton_charged_run algorithm x0 inst.oracle
    have hsmall : ∃ obs ∈ trace,
        lpNorm (conjugateExponent p) obs.gradient ≤ eps := by
      refine ⟨inst.oracle.observe x0, by simp [trace], ?_⟩
      simpa [G, O3.PairOracle.observe] using hsmall0
    have hout := output_guarantee trial p L R eps x0 inst.oracle trace
      hrun.2.1 hsmall
    refine ⟨hrun, hout.1, hout.2, ?_⟩
    have hpow : 0 ≤ (L * R / eps) ^ (p / (p + 2)) :=
      Real.rpow_nonneg (by positivity) _
    have hC := trialConstant_pos p hp
    simp only [trace, List.length_cons, List.length_nil]
    nlinarith
  · have hG : eps < G := lt_of_not_ge hsmall0
    have hDG : R ≥ G / L := by
      apply (div_le_iff₀ hL).2
      simpa [mul_comm] using hGLR
    obtain ⟨report, w, hexec, hcert, hop, hcalls⟩ :=
      explicit_aboveLocalTrial p hp eps L R heps hL hR x0 cached inst
        (by rfl) hG hDG
    obtain ⟨fuel, hfuel⟩ := hexec
    obtain ⟨suffix, htrace, hgenerated, hexactSuffix⟩ :=
      runFuel_suffix trial inst.oracle hfuel
    simp only [List.nil_append] at htrace
    subst suffix
    rcases hcert with
      ⟨hexactReport, hguardExact, hexhaustive, hsuccess, hscale, hradius⟩
    have hsuccessOutcome : ∃ obs,
        report.outcome = .success obs := by
      rcases hexhaustive with hsucc | hscaleOrRadius
      · exact hsucc
      · rcases hscaleOrRadius with ⟨failed, hfailed⟩ | ⟨terminal, hterminal⟩
        · obtain ⟨_, _, _, _, hlt⟩ := hscale failed hfailed
          rw [hinstL] at hlt
          linarith
        · obtain ⟨_, _, _, _, hlt⟩ := hradius terminal hterminal
          linarith
    obtain ⟨terminal, hterminal⟩ := hsuccessOutcome
    have hterminalData := hsuccess terminal hterminal
    let trace := cached.observation :: report.trace
    have hcharged : ChargedKnownParameterRun algorithm x0 inst.oracle trace := by
      refine ⟨?_, ?_, by simp [trace], by simp [trace, cached, O3.PairOracle.observe]⟩
      · exact chargedTrace_generated trial L R eps x0 cached.observation report.trace
          (by simp [cached, O3.PairOracle.observe]) hgenerated
      · intro obs hmem
        rcases List.mem_cons.mp hmem with hfirst | hrest
        · subst obs
          rfl
        · exact hexactReport obs hrest
    have hsmall : ∃ obs ∈ trace,
        lpNorm (conjugateExponent p) obs.gradient ≤ eps := by
      exact ⟨terminal, by simp [trace, hterminalData.1], hterminalData.2.2.2⟩
    have hout := output_guarantee trial p L R eps x0 inst.oracle trace
      hcharged.2.1 hsmall
    refine ⟨trace, ?_⟩
    dsimp only
    refine ⟨hcharged, hout.1, hout.2, ?_⟩
    have hpow : 0 ≤ (L * R / eps) ^ (p / (p + 2)) :=
      Real.rpow_nonneg (by positivity) _
    have hC := trialConstant_pos p hp
    have hlength : (trace.length : ℝ) = (report.calls : ℝ) + 1 := by
      simp [trace, TrialReport.calls]
    rw [hlength]
    nlinarith
end V7.Stage5AboveTwoLowerS5F
