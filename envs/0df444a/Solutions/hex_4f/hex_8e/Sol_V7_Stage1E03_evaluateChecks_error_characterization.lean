-- Prove2me | solution 1 for V7.Stage1E03.evaluateChecks_error_characterization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:06:46.188521+00:00
-- url     : https://prove2.me/submissions/3c85cf1e-78f4-4661-8e0c-3630375307b1

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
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
namespace V7.Stage1E03
theorem _root_.solution (p M : ℝ) :
    ∀ (checks prior : List (ObservableGuardCheck d)) failed,
      evaluateChecks p M checks = .error (prior, failed) →
      prior <+: checks ∧
      prior.getLast? = some failed ∧
      (∀ check ∈ prior.dropLast, CheckHolds p M check) ∧
      ¬ CheckHolds p M failed := by
  intro checks
  induction checks with
  | nil =>
      intro prior failed h
      simp [evaluateChecks] at h
  | cons check checks ih =>
      intro prior failed h
      simp only [evaluateChecks] at h
      by_cases hcheck : CheckHolds p M check
      · simp only [hcheck, ↓reduceIte] at h
        cases htail : evaluateChecks p M checks with
        | ok passed => simp [htail] at h
        | error err =>
            rcases err with ⟨tail, tailFailed⟩
            simp only [htail] at h
            injection h with hp
            injection hp with hprior hfailed
            subst prior
            subst failed
            obtain ⟨hprefix, hlast, hpassed, hbad⟩ :=
              ih tail tailFailed htail
            refine ⟨?_, ?_, ?_, hbad⟩
            · exact (List.cons_prefix_cons).2 ⟨rfl, hprefix⟩
            · have htailne : tail ≠ [] := by
                intro hnil
                subst tail
                simp at hlast
              cases tail with
              | nil => contradiction
              | cons first rest => simpa using hlast
            · intro g hg
              have htailne : tail ≠ [] := by
                intro hnil
                subst tail
                simp at hlast
              simp only [List.dropLast_cons_of_ne_nil htailne,
                List.mem_cons] at hg
              rcases hg with rfl | hg
              · exact hcheck
              · exact hpassed g hg
      · simp only [hcheck, ↓reduceIte] at h
        injection h with hp
        injection hp with hprior hfailed
        subst prior
        subst failed
        exact ⟨by simp, by simp, by simp, hcheck⟩
end V7.Stage1E03
