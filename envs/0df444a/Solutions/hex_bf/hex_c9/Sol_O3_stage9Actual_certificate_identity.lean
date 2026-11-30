-- Prove2me | solution 1 for O3.stage9Actual_certificate_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:47.504308+00:00
-- url     : https://prove2.me/submissions/d3421f8c-af90-43a3-b5bd-1c97274578ed

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a4.hex_f9.Thm_O3_Stage9Certificate_ogmgCertificate_identity_of_pairing_balance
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
import Theorems.hex_ed.hex_2c.Thm_O3_stage9Execution_velocity_p_relation
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_9c.hex_7a.Thm_O3_stage9_pairing_balance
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
theorem _root_.solution
    (n : ℕ) (hn : 1 ≤ n) (oracle : PairOracle d) (M : ℝ) (U : Vec d)
    (fstar : ℝ) (hM : M ≠ 0) :
    let cfg := stage9ExecutionConfig n oracle M U
    ogmgFunctionValue cfg 0 - fstar -
        (stage9Theta n 0) ^ 2 / (2 * M) * ogmgGradientSq cfg n =
      Stage9Certificate.ogmgCertificateRhs n (stage9Kappa n)
        (stage9ActualPsi cfg fstar) (ogmgPairTerm cfg) := by
  dsimp only
  apply Stage9Certificate.ogmgCertificate_identity_of_pairing_balance
    n M (stage9Theta n 0) fstar
    (ogmgFunctionValue (stage9ExecutionConfig n oracle M U))
    (ogmgGradientSq (stage9ExecutionConfig n oracle M U))
    (stage9Kappa n) (ogmgPairTerm (stage9ExecutionConfig n oracle M U))
    hM (stage9Kappa_zero n)
  have hvelocity : ∀ k, 1 ≤ k → k ≤ n →
      M • (ogmgV (stage9ExecutionConfig n oracle M U) k -
        ogmgV (stage9ExecutionConfig n oracle M U) (k - 1)) =
        (-stage9Theta n k) •
          (stage9P (stage9Theta n)
              (ogmgGradient (stage9ExecutionConfig n oracle M U)) k +
            stage9P (stage9Theta n)
              (ogmgGradient (stage9ExecutionConfig n oracle M U)) (k + 1)) := by
    intro k hk _
    have h := stage9Execution_velocity_p_relation n oracle M U hM k
    dsimp only at h
    rw [show (ogmgState (stage9ExecutionConfig n oracle M U) k).previousV =
        ogmgV (stage9ExecutionConfig n oracle M U) (k - 1) by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp] at h
    exact h
  change Stage9Certificate.ogmgPairingAggregate n (stage9Kappa n)
      (stage9PairTerm
        (ogmgGradient (stage9ExecutionConfig n oracle M U))
        (ogmgV (stage9ExecutionConfig n oracle M U))) = _
  exact stage9_pairing_balance n hn M hM
      (ogmgGradient (stage9ExecutionConfig n oracle M U))
      (ogmgV (stage9ExecutionConfig n oracle M U)) hvelocity
end O3
