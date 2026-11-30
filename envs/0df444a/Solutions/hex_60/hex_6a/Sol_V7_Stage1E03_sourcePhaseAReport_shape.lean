-- Prove2me | solution 1 for V7.Stage1E03.sourcePhaseAReport_shape
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:38.79097+00:00
-- url     : https://prove2.me/submissions/f4e4a64f-9f29-4d78-a749-841863e18c98

import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_46.hex_40.Thm_V7_Stage1E03_phaseATraceFrom_succ
import Theorems.hex_37.hex_3e.Thm_V7_Stage1E03_phaseAGuardsFrom_succ
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_64.hex_08.Thm_V7_Stage1E03_prepend_failureLedger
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
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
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
attribute [local simp] V7.Stage1E03.ogmgStep_eq_source
attribute [local simp] V7.Stage1E03.phaseABudget_eq
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero


attribute [local simp] V7.Stage1E03.phaseATraceFrom_zero
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_zero
attribute [local simp] V7.Stage1E03.phaseATraceFrom_length
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_length

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.shapesPropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) : ∀ fuel k, k + fuel = n →
    let report := sourcePhaseAReport inst eps M n k fuel
    (∃ r < fuel, ∃ failed,
      FailureLedger 2 M report failed ∧
      GuardPairsInTrace report ∧
      report.trace <+: phaseATraceFrom inst M k fuel ∧
      report.checkedGuards <+: phaseAGuardsFrom inst M k fuel ∧
      report.trace.length = 2 * (r + 1) ∧
      report.checkedGuards.length = r + 1 ∧
      failed.kind = .upperModel) ∨
    ((∀ check ∈ phaseAGuardsFrom inst M k fuel, CheckHolds 2 M check) ∧
      report = prependReport (phaseATraceFrom inst M k fuel)
        (phaseAGuardsFrom inst M k fuel)
        (sourcePhaseBReport inst eps M n
          (sourceEstimateState inst.oracle M x0 n).accelerated)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro k hkn
      have hk : k = n := by omega
      subst k
      right
      constructor
      · simp
      · simp [sourcePhaseAReport, prependReport]
  | succ fuel ih =>
      intro k hkn
      let oy := inst.oracle.observe (estimateQuery M x0 k
        (sourceEstimateState inst.oracle M x0 k))
      let ox := inst.oracle.observe
        (sourceEstimateState inst.oracle M x0 (k + 1)).accelerated
      let check := upperCheck oy ox
      have htail := ih (k + 1) (by omega)
      simp only [sourcePhaseAReport]
      dsimp only [oy, ox, check] at htail ⊢
      let g := upperCheck
        (inst.oracle.observe (estimateQuery M x0 k
          (sourceEstimateState inst.oracle M x0 k)))
        (inst.oracle.observe
          (sourceEstimateState inst.oracle M x0 (k + 1)).accelerated)
      by_cases hg : CheckHolds 2 M g
      · dsimp only [g] at hg
        simp only [hg, ↓reduceIte]
        rcases htail with hfail | hpass
        · left
          rcases hfail with ⟨r, hr, failed, hledger, hpairs, htp, hgp,
            htlen, hglen, hkind⟩
          refine ⟨r + 1, by omega, failed, ?_, ?_, ?_, ?_, ?_, ?_, hkind⟩
          · apply prepend_failureLedger 2 M _ [g] _ failed
            · dsimp only [g]
              simpa using hg
            · exact hledger
          · intro q hq
            simp only [prependReport, List.mem_append, List.mem_singleton] at hq ⊢
            rcases hq with rfl | hq
            · dsimp only [upperCheck]
              constructor <;> simp
            · rcases hpairs q hq with ⟨hx, hy⟩
              exact ⟨Or.inr hx, Or.inr hy⟩
          · rw [phaseATraceFrom_succ]
            rcases htp with ⟨rest, hrest⟩
            refine ⟨rest, ?_⟩
            simp only [prependReport]
            rw [List.append_assoc, hrest]
          · rw [phaseAGuardsFrom_succ]
            rcases hgp with ⟨rest, hrest⟩
            refine ⟨rest, ?_⟩
            simp only [prependReport]
            rw [List.append_assoc, hrest]
          · simp [prependReport, htlen]
            omega
          · simp [prependReport, hglen]
        · right
          rcases hpass with ⟨hall, heq⟩
          constructor
          · rw [phaseAGuardsFrom_succ]
            intro q hq
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with rfl | hq
            · exact hg
            · exact hall q hq
          · rw [heq, phaseATraceFrom_succ, phaseAGuardsFrom_succ]
            simp [prependReport, List.append_assoc]
      · dsimp only [g] at hg
        simp only [hg, ↓reduceIte]
        left
        refine ⟨0, by omega, g, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
        · dsimp only [g]
          exact ⟨rfl, by simp, by simp, hg⟩
        · intro q hq
          simp only [List.mem_singleton] at hq
          subst q
          simp [upperCheck]
        · rw [phaseATraceFrom_succ]
          exact List.prefix_append _ _
        · rw [phaseAGuardsFrom_succ]
          exact List.prefix_append _ _
        · rfl
        · rfl
end V7.Stage1E03
