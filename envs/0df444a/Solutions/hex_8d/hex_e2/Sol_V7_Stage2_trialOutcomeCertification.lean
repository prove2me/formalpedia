-- Prove2me | solution 1 for V7.Stage2.trialOutcomeCertification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:01:08.893557+00:00
-- url     : https://prove2.me/submissions/ee567952-beaf-49b6-90b8-238df8486019

import Definitions.hex_1e.hex_08.Def_V7_Proofs_Stage2_PathShape
import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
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
import Theorems.hex_f8.hex_6d.Thm_V7_Stage2_controllerPath_has_grid
import Theorems.hex_ee.hex_8e.Thm_V7_Stage2_dyadic_geometric_sum_le_endpoint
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


section
set_option autoImplicit true
namespace V7
namespace Stage2
open scoped BigOperators
private theorem indexed_visit_bounds {p eps G Ma Da L R : ℝ}
    (hp : 1 < p) (heps : 0 < eps) (hG : 0 < G) (hMa : 0 < Ma)
    (hDa : 0 < Da) (hDaEq : Da = G / Ma) (hMaBound : Ma < 2 * L)
    (hDaBound : Da ≤ 2 * R) (cached : CachedPair d) (oracle : PairOracle d)
    (visits : List ControllerVisit) (reports : List (TrialReport d))
    (schedules : List (List (ObservableGuardCheck d)))
    (hpath : ControllerPath G Ma Da visits reports)
    (hledger : ∀ i < reports.length, ∃ visit report schedule,
      VisitAt visits i visit ∧ ReportAt reports i report ∧
      (schedules.drop i).head? = some schedule ∧
      GuardLedgerComplete p report schedule ∧ visit.D ≥ G / visit.M ∧
      TrialCertificate eps p visit.M visit.D L R cached oracle report) :
    ∀ i (hi : i < visits.length),
      0 < visits[i].M ∧ 0 < visits[i].D ∧
      visits[i].M < 2 * L ∧ visits[i].D ≤ 2 * R := by
  intro i
  induction i with
  | zero =>
      intro hi
      have hhead := hpath.2.1
      rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hhead
      have hzero : visits[0] = (⟨Ma, Da⟩ : ControllerVisit) := hhead.2
      rw [hzero]
      exact ⟨hMa, hDa, hMaBound, hDaBound⟩
  | succ i ih =>
      intro hi
      have hiPrev : i < visits.length := by omega
      have hiReport : i < reports.length := by rw [← hpath.1]; exact hiPrev
      obtain ⟨visit, report, schedule, hvisitAt, hreportAt, hschedule,
        hcomplete, hlower, hcert⟩ := hledger i hiReport
      have hvisitEq : visit = visits[i] := by
        have hget := List.getElem?_eq_getElem hiPrev
        simp only [VisitAt, List.head?_drop] at hvisitAt
        exact Option.some.inj (hvisitAt.symm.trans hget)
      have hreportEq : report = reports[i] := by
        have hget := List.getElem?_eq_getElem hiReport
        simp only [ReportAt, List.head?_drop] at hreportAt
        exact Option.some.inj (hreportAt.symm.trans hget)
      subst visit
      subst report
      have hvisitNext : VisitAt visits (i + 1) visits[i + 1] := by
        simpa [VisitAt, List.head?_drop] using
          (List.getElem?_eq_getElem hi)
      have hstep := hpath.2.2 i visits[i] visits[i + 1] reports[i]
        (by simpa using hi)
        (by simpa [VisitAt, List.head?_drop] using
          (List.getElem?_eq_getElem hiPrev)) hvisitNext
        (by simpa [ReportAt, List.head?_drop] using
          (List.getElem?_eq_getElem hiReport))
      obtain ⟨hMpos, hDpos, hMbound, hDbound⟩ := ih hiPrev
      rcases hcert with ⟨htrace, hdata, hexhaustive, hsuccess, hscale, hradius⟩
      cases houtcome : reports[i].outcome with
      | success terminal => simp [houtcome] at hstep
      | radius terminal =>
          simp [houtcome] at hstep
          have hrad := hradius terminal houtcome
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hstep.1]; exact hMpos
          · rw [hstep.2]; positivity
          · rw [hstep.1]; exact hMbound
          · rw [hstep.2]
            linarith [hrad.2.2.2.2]
      | scale failed =>
          simp [houtcome] at hstep
          have hsc := hscale failed houtcome
          have hprevML : visits[i].M < L := hsc.2.2.2.2
          have hhalf : G / visits[i + 1].M = (G / visits[i].M) / 2 := by
            rw [hstep.1]
            field_simp [hMpos.ne']
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hstep.1]; positivity
          · rw [hstep.2]
            exact div_pos hG (by rw [hstep.1]; positivity)
          · rw [hstep.1]
            linarith
          · rw [hstep.2, hhalf]
            linarith
private theorem path_geometric_sums {eps G Ma R : ℝ}
    (heps : 0 < eps) (hG : 0 < G) (hMa : 0 < Ma) (hR : 0 ≤ R)
    (S : ℕ) (lastRadius : ℕ → ℕ) :
    let Ms : ℕ → ℝ := fun s => (2 : ℝ) ^ s * Ma
    let Dsj : ℕ → ℕ → ℝ := fun s j => (2 : ℝ) ^ j * G / Ms s
    let kappa : ℕ → ℕ → ℝ := fun s j => Ms s * Dsj s j / eps
    ∀ a : ℝ, 0 < a →
      (∀ s ≤ S,
        ∑ j ∈ Finset.range (lastRadius s + 1), (kappa s j) ^ a ≤
          (kappa s (lastRadius s)) ^ a / (1 - (2 : ℝ) ^ (-a))) ∧
      (∑ s ∈ Finset.range (S + 1), (Ms s * R / eps) ^ a ≤
        (Ms S * R / eps) ^ a / (1 - (2 : ℝ) ^ (-a))) := by
  dsimp
  intro a ha
  constructor
  · intro s hs
    have hMs : (2 : ℝ) ^ s * Ma ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hMa.ne'
    have hkappa : ∀ j : ℕ,
        ((2 : ℝ) ^ s * Ma) * ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps =
          (2 : ℝ) ^ j * (G / eps) := by
      intro j
      field_simp [hMs, heps.ne']
    simp_rw [hkappa]
    exact dyadic_geometric_sum_le_endpoint ha (div_nonneg hG.le heps.le)
      (lastRadius s)
  · have hrewrite : ∀ s : ℕ,
        (2 : ℝ) ^ s * Ma * R / eps = (2 : ℝ) ^ s * (Ma * R / eps) := by
      intro s
      ring
    simp_rw [hrewrite]
    exact dyadic_geometric_sum_le_endpoint ha
      (div_nonneg (mul_nonneg hMa.le hR) heps.le) S
end Stage2
end V7
end

set_option autoImplicit true
open V7
open V7.Stage2
open scoped BigOperators
namespace V7.Stage2
theorem _root_.solution : TrialOutcomeCertificationStatement := by
  intro p hp d eps G Ma Da L R heps hG hMa hDa hDaEq hMaBound hDaBound
    cached oracle visits reports schedules hpath hschedules hledger
  have hb := indexed_visit_bounds hp heps hG hMa hDa hDaEq hMaBound hDaBound
    cached oracle visits reports schedules hpath hledger
  have hR : 0 ≤ R := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro visit hmem
    rw [List.mem_iff_get] at hmem
    obtain ⟨i, rfl⟩ := hmem
    exact (hb i.val i.isLt).2.2.1
  · intro visit hmem
    rw [List.mem_iff_get] at hmem
    obtain ⟨i, rfl⟩ := hmem
    exact (hb i.val i.isLt).2.2.2
  · obtain ⟨S, lastRadius, hgrid⟩ := controllerPath_has_grid hMa hDaEq hpath
    refine ⟨S, lastRadius, ?_, ?_⟩
    · simpa [pathGrid, pathVisit, pathScale, pathRadius] using hgrid
    · exact path_geometric_sums heps hG hMa hR S lastRadius
end V7.Stage2
