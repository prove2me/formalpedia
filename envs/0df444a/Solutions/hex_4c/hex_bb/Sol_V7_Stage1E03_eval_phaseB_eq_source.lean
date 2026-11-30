-- Prove2me | solution 1 for V7.Stage1E03.eval_phaseB_eq_source
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:40:44.965258+00:00
-- url     : https://prove2.me/submissions/c0a863b8-77cf-47a7-967b-d756a42cd0f0

import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_90.hex_b9.Thm_V7_Stage1E03_allInterpolationChecks_eq_source
import Theorems.hex_e0.hex_a0.Thm_V7_Stage1E03_eval_terminal_eq_source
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
attribute [local simp] V7.Stage1E03.phaseABudget_eq
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero


attribute [local simp] V7.Stage1E03.ogmgStep_eq_source

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.refinementPropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (U : Point d) : ∀ fuel i
    (exec : O3.OGMGExecutionState d) (obsAt : ℕ → Observation d)
    (history : List (Observation d))
    (guards : List (ObservableGuardCheck d)),
    i + fuel = n →
    exec = O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) i →
    (∀ j, j ≤ i → obsAt j = inst.oracle.observe
      (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) j).current) →
    Program.eval inst.oracle (fuel + 1)
      (phaseBProgram eps M n i exec obsAt guards fuel) history =
      prependReport history guards
        (let cfg := O3.stage9ExecutionConfig n inst.oracle M U
         let pre := (List.range fuel).map fun j =>
           inst.oracle.observe (O3.ogmgState cfg (i + j + 1)).current
         prependReport pre [] (sourcePhaseBSuffix inst eps M n U)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i exec obsAt history guards hin hexec hobs
      have hi : i = n := by omega
      subst i
      subst exec
      have hchecks := allInterpolationChecks_eq_source inst M n U obsAt hobs
      simp only [phaseBProgram, Program.eval, List.range_zero, List.map_nil,
        prependReport, List.nil_append]
      rw [hchecks]
      unfold sourcePhaseBSuffix
      dsimp only
      cases heval : evaluateChecks 2 M
          (allInterpolationChecks n fun i => inst.oracle.observe
            (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) i).current) with
      | error err =>
          rcases err with ⟨prior, failed⟩
          simp only [heval]
          change (⟨history, guards ++ prior, .scale failed⟩ : TrialReport d) = _
          simp
      | ok passed =>
          simp only [heval]
          rw [eval_terminal_eq_source inst eps M n U _ history
            (guards ++ passed) (hobs n (le_refl n))]
          simp [prependReport, List.append_assoc]
  | succ fuel ih =>
      intro i exec obsAt history guards hin hexec hobs
      have hi : i < n := by omega
      subst exec
      let cfg := O3.stage9ExecutionConfig n inst.oracle M U
      let oi := inst.oracle.observe (O3.ogmgState cfg (i + 1)).current
      let obsNext := fun j => if j = i + 1 then oi else obsAt j
      have hobsNext : ∀ j, j ≤ i + 1 → obsNext j =
          inst.oracle.observe (O3.ogmgState cfg j).current := by
        intro j hj
        by_cases hjnew : j = i + 1
        · simp [obsNext, hjnew, oi]
        · have hji : j ≤ i := by omega
          simp [obsNext, hjnew, hobs j hji, cfg]
      have htail := ih (i + 1) (O3.ogmgState cfg (i + 1)) obsNext
        (history ++ [oi]) guards (by omega) rfl hobsNext
      have hpre :
          inst.oracle.observe (O3.ogmgState cfg (i + 1)).current ::
            (List.range fuel).map (fun j => inst.oracle.observe
              (O3.ogmgState cfg (i + 1 + j + 1)).current) =
          (List.range (fuel + 1)).map (fun j => inst.oracle.observe
            (O3.ogmgState cfg (i + j + 1)).current) := by
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, Function.comp_apply,
          Nat.add_zero]
        congr 1
        apply List.map_congr_left
        intro a ha
        congr 3 <;> omega
      simp only [phaseBProgram, Program.eval]
      have hoi := hobs i (by omega)
      rw [hoi, ogmgStep_eq_source]
      dsimp only [cfg, oi, obsNext] at htail ⊢
      rw [htail]
      dsimp only [cfg] at hpre
      simp only [prependReport, List.append_assoc]
      rw [← hpre]
      rfl
end V7.Stage1E03
