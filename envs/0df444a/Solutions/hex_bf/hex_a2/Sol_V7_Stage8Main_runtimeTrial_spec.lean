-- Prove2me | solution 1 for V7.Stage8Main.runtimeTrial_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:51:55.912384+00:00
-- url     : https://prove2.me/submissions/cc2bbeda-9b41-4508-9da6-66fbcd419a7d

import Definitions.hex_cd.hex_5c.Def_V7_Proofs_Stage8Main_RuntimeMachine
import Definitions.hex_79.hex_17.Def_V7_Proofs_Stage8Main_LocalSpec
import Theorems.hex_d5.hex_b2.Thm_V7_Stage8Main_RuntimeControllerState_D_ge_base
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_aa.hex_24.Thm_O3_aboveAccumulatedWeight_zero
import Theorems.hex_6f.hex_da.Thm_O3_aboveLevel_zero
import Theorems.hex_f4.hex_0d.Thm_O3_abovePhaseTrace_length
import Theorems.hex_7e.hex_5b.Thm_O3_aboveRestartTrace_length
import Theorems.hex_69.hex_64.Thm_O3_belowPhaseTrace_length
import Theorems.hex_5a.hex_0e.Thm_O3_belowWeightIncrement_zero
import Theorems.hex_83.hex_05.Thm_O3_belowWeight_one
import Theorems.hex_06.hex_1c.Thm_O3_belowWeight_zero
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
import Theorems.hex_3b.hex_0d.Thm_V7_Stage1E03_one_le_horizon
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
import Theorems.hex_a5.hex_46.Thm_V7_Stage3BelowTwoS3F_one_le_horizon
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
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
import Theorems.hex_1c.hex_20.Thm_V7_Stage8Main_aboveTrialFor_spec
import Theorems.hex_ca.hex_62.Thm_V7_Stage8Main_belowTrialFor_spec
import Theorems.hex_66.hex_c5.Thm_V7_Stage8Main_euclideanTrialFor_spec
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.aboveAccumulatedWeight_zero
attribute [local simp] O3.aboveLevel_zero
attribute [local simp] O3.abovePhaseTrace_length
attribute [local simp] O3.aboveRestartTrace_length
attribute [local simp] O3.belowPhaseTrace_length
attribute [local simp] O3.belowWeightIncrement_zero
attribute [local simp] O3.belowWeight_one
attribute [local simp] O3.belowWeight_zero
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


section
set_option autoImplicit true
namespace V7.Stage8Main
private theorem report_trace_nonempty_of_accounting
    {eps p M D L R : ℝ} {cached : CachedPair d} {oracle : PairOracle d}
    {report : TrialReport d}
    (hcert : TrialCertificate eps p M D L R cached oracle report)
    (haccount : report.consecutiveGuardAccounting) : report.trace ≠ [] := by
  intro hnil
  rcases hcert with ⟨_, _, _, hsuccess, hscale, hradius⟩
  cases hout : report.outcome with
  | success terminal =>
      have hmem := (hsuccess terminal hout).1
      simpa [hnil] using hmem
  | radius terminal =>
      have hmem := (hradius terminal hout).1
      simpa [hnil] using hmem
  | scale failed =>
      have hmem := (hscale failed hout).1
      have hlen : report.checkedGuards.length = 0 := by
        simpa [TrialReport.consecutiveGuardAccounting, hout,
          TrialReport.calls, hnil] using haccount
      have hne : report.checkedGuards ≠ [] := by
        intro hg
        simpa [hg] using hmem
      have hpos : 0 < report.checkedGuards.length := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hne (List.eq_nil_of_length_eq_zero hz)
      omega
private theorem euclidean_contract_trace_nonempty
    {x0 : Point d} {M D : ℝ} {inst : PositiveInstance 2 d x0}
    {report : TrialReport d} {m n : ℕ}
    {phaseA : EuclideanGapData d m} {phaseB : OGMGData d n}
    (hm : 1 ≤ m) (hn : n = m)
    (hcontract : EuclideanTrialOperationalContract x0 M D inst report phaseA phaseB) :
    report.trace ≠ [] := by
  intro hnil
  rcases hcontract with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hstop, hsuccess, hradius⟩
  cases hout : report.outcome with
  | success terminal =>
      have htrace := (hsuccess terminal hout).2.1
      have hlen : 0 < report.trace.length := by
        rw [htrace]
        simp [euclideanPlannedTrace]
      simpa [hnil] using hlen
  | radius terminal =>
      have htrace := (hradius terminal hout).1
      have hlen : 0 < report.trace.length := by
        rw [htrace]
        simp [euclideanPlannedTrace]
      simpa [hnil] using hlen
  | scale failed =>
      rcases hstop failed hout with hupper | hinterp | hterminal
      · rcases hupper with ⟨_, k, hk, _, htrace⟩
        have hlen : 0 < report.trace.length := by
          rw [htrace]
          simp [euclideanPlannedTrace]
        simpa [hnil] using hlen
      · have htrace := hinterp.2
        have hlen : 0 < report.trace.length := by
          rw [htrace]
          simp [euclideanPlannedTrace, hn]
          omega
        simpa [hnil] using hlen
      · have htrace := hterminal.2.2
        have hlen : 0 < report.trace.length := by
          rw [htrace]
          simp [euclideanPlannedTrace]
        simpa [hnil] using hlen
private theorem coco_complete {p : ℝ} (hp2 : p ≠ 2)
    {report : TrialReport d}
    (hkinds : CheckedGuardsHaveKinds report [.cocoercivity]) :
    GuardLedgerComplete p report report.checkedGuards := by
  refine ⟨List.prefix_refl _, ?_, ?_⟩
  · intro check hcheck
    have hk := hkinds check hcheck
    simp only [List.mem_singleton] at hk
    simp [GuardAllowedInRegime, hp2, hk]
  · intro terminal _
    rfl
private theorem euclidean_complete {report : TrialReport d}
    (hkinds : CheckedGuardsHaveKinds report
      [.upperModel, .interpolation, .terminalDescent]) :
    GuardLedgerComplete 2 report report.checkedGuards := by
  refine ⟨List.prefix_refl _, ?_, ?_⟩
  · intro check hcheck
    have hk := hkinds check hcheck
    simpa [GuardAllowedInRegime] using hk
  · intro terminal _
    rfl
end V7.Stage8Main
end

set_option autoImplicit true
open V7 V7.Stage8Main
namespace V7.Stage8Main
theorem _root_.solution (data : RuntimeData d)
    (state : RuntimeControllerState d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (hcached : data.cached.observation = inst.oracle.observe data.input.x0)
    (hlarge : data.input.eps < lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0)) :
    Nonempty (LocalRunSpec data state inst) := by
  have hDbase := state.D_ge_base data
  have hGvalue : data.G = lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0) := by
    rw [data.G_eq, hcached]
    rfl
  rw [hGvalue] at hDbase
  by_cases hp2 : data.input.p < 2
  · obtain ⟨report, w, hexec, hcert, hcontract, _, hcalls⟩ :=
      belowTrialFor_spec data.input.p data.hp hp2 data.input.eps
        (state.M data) (state.D data) data.heps (state.M_pos data)
        (state.D_pos data) data.input.x0 data.cached inst hcached hlarge hDbase
    rcases hcontract with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hkinds, _, haccount, _⟩
    refine ⟨⟨report, ?_, hcert, ?_, ?_, ?_⟩⟩
    · simpa [runtimeTrial, hp2] using hexec
    · exact coco_complete (ne_of_lt hp2) hkinds
    · exact report_trace_nonempty_of_accounting hcert haccount
    · simpa [runtimeCoefficient, hp2, localCostExponent, le_of_lt hp2,
        Real.sqrt_eq_rpow] using hcalls
  · by_cases hpEq : data.input.p = 2
    · let inst2 : PositiveInstance 2 d data.input.x0 :=
        { oracle := inst.oracle
          L := inst.L
          L_pos := inst.L_pos
          coordinateGradient := inst.coordinateGradient
          convex := inst.convex
          minimizerNonempty := inst.minimizerNonempty
          smooth := by simpa [hpEq] using inst.smooth }
      have hq : conjugateExponent (2 : ℝ) = 2 := by
        norm_num [conjugateExponent, O3.conjugateExponent, Real.conjExponent]
      have hlarge2 : data.input.eps <
          lpNorm 2 (inst2.oracle.gradient data.input.x0) := by
        simpa [inst2, hpEq, hq] using hlarge
      have hDbase2 : state.D data ≥
          lpNorm 2 (inst2.oracle.gradient data.input.x0) / state.M data := by
        simpa [inst2, hpEq, hq] using hDbase
      obtain ⟨hmEq, hnEq, hspec⟩ := euclideanTrialFor_spec data.input.eps
        (state.M data) (state.D data) data.heps (state.M_pos data)
        (state.D_pos data) data.input.x0 data.cached
      obtain ⟨report, phaseA, phaseB, hexec, hcert, hcontract, _, hcalls⟩ :=
        hspec inst2 (by simpa [inst2] using hcached) hlarge2 hDbase2
      have hm : 1 ≤ euclideanM data.input.eps (state.M data) (state.D data)
          data.heps (state.M_pos data) (state.D_pos data)
          data.input.x0 data.cached := by
        rw [hmEq]
        apply V7.Stage1E03.one_le_horizon
        have hMD : data.input.eps < state.M data * state.D data := by
          have hmul := mul_le_mul_of_nonneg_left hDbase2 (state.M_pos data).le
          have hcancel : state.M data *
              (lpNorm 2 (inst2.oracle.gradient data.input.x0) / state.M data) =
              lpNorm 2 (inst2.oracle.gradient data.input.x0) := by
            field_simp [(state.M_pos data).ne']
          rw [hcancel] at hmul
          linarith
        exact (le_div_iff₀ data.heps).2 (by simpa using hMD.le)
      have hkinds := hcontract.2.2.2.2.2.2.2.2.2.1
      refine ⟨⟨report, ?_, ?_, ?_,
        euclidean_contract_trace_nonempty hm hnEq hcontract, ?_⟩⟩
      · simpa [runtimeTrial, hp2, hpEq, inst2] using hexec
      · simpa [hpEq, inst2, PositiveInstance.R, minimizerDistance] using hcert
      · simpa [hpEq] using euclidean_complete hkinds
      · simpa [runtimeCoefficient, hp2, hpEq, localCostExponent,
        Real.sqrt_eq_rpow] using hcalls
    · have hpAbove : 2 < data.input.p :=
        lt_of_le_of_ne (le_of_not_gt hp2) (Ne.symm hpEq)
      obtain ⟨report, w, hexec, hcert, hcontract, hcalls⟩ :=
        aboveTrialFor_spec data.input.p hpAbove data.input.eps
          (state.M data) (state.D data) data.heps (state.M_pos data)
          (state.D_pos data) data.input.x0 data.cached inst hcached hlarge hDbase
      dsimp only [AboveTrialOperationalContract] at hcontract
      rcases hcontract with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hkinds, _, haccount, _⟩
      refine ⟨⟨report, ?_, hcert, ?_, ?_, ?_⟩⟩
      · simpa [runtimeTrial, hp2, hpEq] using hexec
      · exact coco_complete (ne_of_gt hpAbove) hkinds
      · exact report_trace_nonempty_of_accounting hcert haccount
      · simpa [runtimeCoefficient, hp2, hpEq, localCostExponent,
          not_le_of_gt hpAbove] using hcalls
end V7.Stage8Main
