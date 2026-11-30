-- Prove2me | solution 1 for V7.Stage1E03.sourcePhaseB_dynamics
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:19:58.195812+00:00
-- url     : https://prove2.me/submissions/c1e0f078-da4c-4def-82c4-8ae5c7be8fd3

import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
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
import Theorems.hex_e1.hex_dc.Thm_O3_ogmgState_succ_current
import Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
import Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
import Theorems.hex_69.hex_da.Thm_O3_ogmgState_zero_previousV
import Theorems.hex_76.hex_80.Thm_O3_ogmgV_eq
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_f1.hex_60.Thm_O3_stage9Theta_of_pos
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


attribute [local simp] V7.Stage1E03.sourceEstimateState_zero
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ

set_option autoImplicit true
open scoped BigOperators
open V7
open V7.Stage1E03
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n : ℕ) (U : Point d) (hM : 0 < M) (hn : 1 ≤ n) :
    OGMGDynamics (sourcePhaseBData inst M n U) := by
  let cfg := O3.stage9ExecutionConfig n inst.oracle M U
  refine ⟨hn, hM, O3.stage9Theta_endpoint hn, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi hin
    dsimp [sourcePhaseBData]
    rw [O3.stage9Theta_of_pos (by omega)]
    rw [O3.stage9Theta_of_pos (by omega : 0 < i + 1)]
    have hsub : n - i = (n - (i + 1)) + 1 := by
      omega
    rw [hsub, O3.ogmgThetaTail]
    rfl
  · dsimp [sourcePhaseBData]
    rw [O3.stage9Theta_zero, O3.ogmgThetaZero]
    rw [O3.stage9Theta_of_pos (by omega : 0 < (1 : ℕ))]
    rfl
  · intro i hin
    constructor
    · change O3.ogmgV (O3.stage9ExecutionConfig n inst.oracle M U) i =
        (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) i).current -
          (1 / M) • inst.oracle.gradient
            (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) i).current
      rw [O3.ogmgV_eq, O3.ogmgGradient_eq]
      rw [one_div]
      rfl
    · have hprev :
          (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) i).previousV =
            (if i = 0 then U else
              O3.ogmgV (O3.stage9ExecutionConfig n inst.oracle M U) (i - 1)) := by
        cases i with
        | zero => rfl
        | succ k =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact O3.ogmgState_succ_previousV
              (O3.stage9ExecutionConfig n inst.oracle M U) k
      dsimp [sourcePhaseBData, cfg]
      rw [O3.ogmgState_succ_current]
      rw [hprev]
      rfl
  · change O3.ogmgV (O3.stage9ExecutionConfig n inst.oracle M U) n =
      (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) n).current -
        (1 / M) • inst.oracle.gradient
          (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) n).current
    rw [O3.ogmgV_eq, O3.ogmgGradient_eq]
    rw [one_div]
    rfl
end V7.Stage1E03
