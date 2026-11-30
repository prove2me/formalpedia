-- Prove2me | solution 1 for V7.Stage8Main.reportCalls_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:23:38.397054+00:00
-- url     : https://prove2.me/submissions/491d65bc-1cd4-4752-b1d7-b4d5c07ef677

import Definitions.hex_2d.hex_7b.Def_V7_Proofs_Stage8Main_History
import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
import Theorems.hex_3c.hex_2e.Thm_V7_Stage8Main_runtimeCoefficient_pos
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
import Theorems.hex_e5.hex_41.Thm_V7_Stage2Resume_actualReportCallsLeVisitSum
import Theorems.hex_66.hex_64.Thm_V7_Stage2Resume_geometricTrialAmortization
import Theorems.hex_6e.hex_d8.Thm_V7_Stage2Resume_raggedVisitGridSum
import Theorems.hex_8d.hex_e2.Thm_V7_Stage2_trialOutcomeCertification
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
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
import Theorems.hex_c1.hex_0f.Thm_V7_Stage8Main_reportsTrace_append_singleton
import Theorems.hex_46.hex_d8.Thm_V7_geometricTrialAmortization
import Theorems.hex_b3.hex_ab.Thm_V7_trialOutcomeCertification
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
attribute [local simp] V7.Stage8Main.reportsTrace_append_singleton


section
set_option autoImplicit true
namespace V7.Stage8Main
open scoped BigOperators
private theorem indexedLedger (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    {finish : RuntimeFinish d} (hinv : FinishInvariant data inst finish) :
    ∀ i < finish.reports.length, ∃ visit report schedule,
      VisitAt finish.visits i visit ∧ ReportAt finish.reports i report ∧
      ((finish.reports.map TrialReport.checkedGuards).drop i).head? =
        some schedule ∧
      GuardLedgerComplete data.input.p report schedule ∧
      visit.D ≥ data.G / visit.M ∧
      TrialCertificate data.input.eps data.input.p visit.M visit.D
        inst.L inst.R data.cached inst.oracle report := by
  intro i hi
  have hlen := hinv.valid.length_eq
  have hiv : i < finish.visits.length := by simpa [hlen] using hi
  let visit := finish.visits[i]
  let report := finish.reports[i]
  have hv := hinv.valid.get hiv hi
  refine ⟨visit, report, report.checkedGuards, ?_, ?_, ?_, hv.1, hv.2.1, hv.2.2.1⟩
  · simpa [VisitAt, List.head?_drop, visit] using
      (List.getElem?_eq_getElem hiv)
  · simpa [ReportAt, List.head?_drop, report] using
      (List.getElem?_eq_getElem hi)
  · rw [List.head?_drop]
    rw [List.getElem?_map]
    simp [List.getElem?_eq_getElem hi, report]
private theorem indexedCost (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    {finish : RuntimeFinish d} (hinv : FinishInvariant data inst finish) :
    ∀ i < finish.reports.length, ∃ visit report,
      VisitAt finish.visits i visit ∧ ReportAt finish.reports i report ∧
      (report.calls : ℝ) ≤ runtimeCoefficient data *
        (visit.M * visit.D / data.input.eps) ^ localCostExponent data.input.p := by
  intro i hi
  have hlen := hinv.valid.length_eq
  have hiv : i < finish.visits.length := by simpa [hlen] using hi
  let visit := finish.visits[i]
  let report := finish.reports[i]
  have hv := hinv.valid.get hiv hi
  refine ⟨visit, report, ?_, ?_, hv.2.2.2⟩
  · simpa [VisitAt, List.head?_drop, visit] using
      (List.getElem?_eq_getElem hiv)
  · simpa [ReportAt, List.head?_drop, report] using
      (List.getElem?_eq_getElem hi)
end V7.Stage8Main
end

set_option autoImplicit true
open V7 V7.Stage8Main
open scoped BigOperators
namespace V7.Stage8Main
theorem _root_.solution (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (hcached : data.cached.observation = inst.oracle.observe data.input.x0)
    (hlarge : data.input.eps < lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0))
    (hMaBound : data.Ma < 2 * inst.L)
    (hDaBound : data.G / data.Ma ≤ 2 * inst.R)
    {finish : RuntimeFinish d} (hinv : FinishInvariant data inst finish) :
    (((finish.reports.map (fun report => report.calls)).sum : ℕ) : ℝ) ≤
      runtimeCoefficient data * selectedAmort data.input.p data.hp *
        conditionBar inst data.input.eps ^ localCostExponent data.input.p := by
  have hGvalue : data.G = lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0) := by
    rw [data.G_eq]
    rw [hcached]
    rfl
  have hepsG : data.input.eps < data.G := by simpa [hGvalue] using hlarge
  have hDaPos : 0 < data.G / data.Ma := div_pos data.hG data.Ma_pos
  have hR : 0 < inst.R := by linarith
  have hcert := V7.trialOutcomeCertification data.input.p data.hp d
    data.input.eps data.G data.Ma (data.G / data.Ma) inst.L inst.R
    data.heps data.hG data.Ma_pos hDaPos rfl hMaBound hDaBound
    data.cached inst.oracle finish.visits finish.reports
    (finish.reports.map TrialReport.checkedGuards)
    hinv.path (by simp) (indexedLedger data inst hinv)
  rcases hcert.2.2 with ⟨S, lastRadius, hgrid, hgeom⟩
  have hMsBound : ∀ s ≤ S, (2 : ℝ) ^ s * data.Ma < 2 * inst.L := by
    intro s hs
    have hmem :
        ({ M := (2 : ℝ) ^ s * data.Ma,
           D := (2 : ℝ) ^ 0 * data.G / ((2 : ℝ) ^ s * data.Ma) } :
          ControllerVisit) ∈ finish.visits := by
      rw [hgrid]
      apply List.mem_flatMap.mpr
      refine ⟨s, by simp [hs], ?_⟩
      apply List.mem_map.mpr
      exact ⟨0, by simp, rfl⟩
    exact hcert.1 _ hmem
  have hDBound : ∀ s ≤ S, ∀ j ≤ lastRadius s,
      (2 : ℝ) ^ j * data.G / ((2 : ℝ) ^ s * data.Ma) ≤ 2 * inst.R := by
    intro s hs j hj
    have hmem :
        ({ M := (2 : ℝ) ^ s * data.Ma,
           D := (2 : ℝ) ^ j * data.G / ((2 : ℝ) ^ s * data.Ma) } :
          ControllerVisit) ∈ finish.visits := by
      rw [hgrid]
      apply List.mem_flatMap.mpr
      refine ⟨s, by simp [hs], ?_⟩
      apply List.mem_map.mpr
      exact ⟨j, by simp [hj], rfl⟩
    exact hcert.2.1 _ hmem
  have hamort := (Classical.choose_spec
    ((Classical.choose_spec V7.geometricTrialAmortization).2
      data.input.p data.hp)).2 data.input.eps data.G
    inst.L inst.R data.Ma (data.G / data.Ma) data.heps hepsG inst.L_pos hR
    data.Ma_pos hMaBound rfl hDaBound S lastRadius d finish.visits finish.reports
    hinv.path hgrid hMsBound hDBound
  have hsum := hamort.2.1
  have hactual := V7.Stage2Resume.actualReportCallsLeVisitSum
    finish.visits finish.reports hinv.path.1 (indexedCost data inst hinv)
  have hvisitSum :
      (finish.visits.map (fun visit =>
        (visit.M * visit.D / data.input.eps) ^ localCostExponent data.input.p)).sum =
      ∑ s ∈ Finset.range (S + 1),
        ∑ j ∈ Finset.range (lastRadius s + 1),
          ((((2 : ℝ) ^ s * data.Ma) *
            ((2 : ℝ) ^ j * data.G / ((2 : ℝ) ^ s * data.Ma)) /
              data.input.eps) ^ localCostExponent data.input.p) := by
    rw [hgrid]
    exact V7.Stage2Resume.raggedVisitGridSum data.input.eps data.Ma data.G
      (localCostExponent data.input.p) S lastRadius
  rw [hvisitSum] at hactual
  have hcoeff := (runtimeCoefficient_pos data).le
  calc
    (((finish.reports.map (fun report => report.calls)).sum : ℕ) : ℝ)
        ≤ runtimeCoefficient data *
          (∑ s ∈ Finset.range (S + 1),
            ∑ j ∈ Finset.range (lastRadius s + 1),
              ((((2 : ℝ) ^ s * data.Ma) *
                ((2 : ℝ) ^ j * data.G / ((2 : ℝ) ^ s * data.Ma)) /
                  data.input.eps) ^ localCostExponent data.input.p)) := hactual
    _ ≤ runtimeCoefficient data *
        (selectedAmort data.input.p data.hp *
          conditionBar inst data.input.eps ^ localCostExponent data.input.p) := by
      apply mul_le_mul_of_nonneg_left _ hcoeff
      exact hsum
    _ = runtimeCoefficient data * selectedAmort data.input.p data.hp *
        conditionBar inst data.input.eps ^ localCostExponent data.input.p := by
      rw [mul_assoc]
end V7.Stage8Main
