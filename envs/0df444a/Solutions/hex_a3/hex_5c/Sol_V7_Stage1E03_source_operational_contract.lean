-- Prove2me | solution 1 for V7.Stage1E03.source_operational_contract
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:46.904996+00:00
-- url     : https://prove2.me/submissions/d01f16bb-7b4a-40fc-bb4d-69f18fda2225

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Theorems.hex_c0.hex_6b.Thm_V7_Stage1E03_source_lists_eq_carriers
import Theorems.hex_42.hex_a1.Thm_V7_Stage1E03_sourceNewTrace_length
import Theorems.hex_a1.hex_c1.Thm_V7_Stage1E03_sourcePlannedTrace_length
import Theorems.hex_ed.hex_ff.Thm_V7_Stage1E03_fullShape_prefixes
import Theorems.hex_c8.hex_3d.Thm_V7_Stage1E03_sourceSchedule_kinds
import Theorems.hex_90.hex_32.Thm_V7_Stage1E03_source_phaseA_guard_mem
import Theorems.hex_9c.hex_17.Thm_V7_Stage1E03_source_interpolation_guard_mem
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
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
import Theorems.hex_d3.hex_8b.Thm_V7_Stage1E03_sourcePhaseA_dynamics
import Theorems.hex_58.hex_d4.Thm_V7_Stage1E03_sourcePhaseB_dynamics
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
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_length
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_zero
attribute [local simp] V7.Stage1E03.phaseATraceFrom_length
attribute [local simp] V7.Stage1E03.phaseATraceFrom_zero
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero


attribute [local simp] V7.Stage1E03.sourceNewTrace_length
attribute [local simp] V7.Stage1E03.sourcePlannedTrace_length

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M D : ℝ) (n : ℕ) (hM : 0 < M) (hn : 1 ≤ n)
    (report : TrialReport d) (hshape : FullReportShape inst eps M n report) :
    EuclideanTrialOperationalContract x0 M D inst report
      (sourcePhaseAData inst M D n)
      (sourcePhaseBData inst M n (sourceU inst M n)) := by
  have hlists := source_lists_eq_carriers inst M D n
  have hpref := fullShape_prefixes hshape
  refine ⟨rfl, rfl, rfl, rfl, sourcePhaseA_dynamics inst M D n hM,
    rfl, rfl, rfl, sourcePhaseB_dynamics inst M n (sourceU inst M n) hM hn,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro check hmem
    exact sourceSchedule_kinds inst M n check
      (hpref.2.subset hmem)
  · simpa [hlists.2] using hpref.2
  · simpa [hlists.1] using hpref.1
  · intro failed hout
    rcases hshape with hA | hI | hT | hS | hR
    · left
      rcases hA with ⟨r, hr, g, hledger, hpairs, hkind, htp, hgp, htlen, hglen⟩
      have heq : g = failed := by rw [hledger.1] at hout; injection hout
      subst g
      refine ⟨hkind, r, hr, ?_, ?_⟩
      · rw [← hlists.2]
        have heq := List.prefix_iff_eq_take.mp hgp
        rw [heq, hglen]
      · rw [← hlists.1]
        have heq := List.prefix_iff_eq_take.mp htp
        rw [heq, htlen]
    · right; left
      rcases hI with ⟨g, hledger, hpairs, hkind, htrace, hguards⟩
      have heq : g = failed := by rw [hledger.1] at hout; injection hout
      subst g
      refine ⟨hkind, ?_⟩
      rw [← hlists.1, htrace]
      have hp : phaseATraceFrom inst M 0 n ++ sourceNewTrace inst M n <+:
          sourcePlannedTrace inst M n := by
        unfold sourcePlannedTrace
        exact List.prefix_append _ _
      have heq := List.prefix_iff_eq_take.mp hp
      have hlen : (phaseATraceFrom inst M 0 n ++ sourceNewTrace inst M n).length =
          2 * n + n := by simp
      simpa [hlen] using heq
    · right; right
      rcases hT with ⟨g, hledger, hpairs, hkind, htrace, hguards⟩
      have heq : g = failed := by rw [hledger.1] at hout; injection hout
      subst g
      exact ⟨hkind, by simpa [hlists.2] using hguards,
        by simpa [hlists.1] using htrace⟩
    · rcases hS with ⟨terminal, hs, rest⟩
      rw [hs] at hout
      cases hout
    · rcases hR with ⟨terminal, hr, rest⟩
      rw [hr] at hout
      cases hout
  · intro terminal hout
    rcases hshape with hA | hI | hT | hS | hR
    · rcases hA with ⟨r, hr, g, hledger, rest⟩
      rw [hledger.1] at hout
      cases hout
    · rcases hI with ⟨g, hledger, rest⟩
      rw [hledger.1] at hout
      cases hout
    · rcases hT with ⟨g, hledger, rest⟩
      rw [hledger.1] at hout
      cases hout
    · rcases hS with ⟨on, hs, hon, htrace, hguards, hall, hn⟩
      have heq : on = terminal := by rw [hs] at hout; injection hout
      subst terminal
      refine ⟨?_, by simpa [hlists.1] using htrace,
        by simpa [hlists.2] using hguards, ?_, ?_⟩
      · simpa [sourcePhaseBData, sourceU] using hon
      · intro k hk
        exact ⟨exactGuardCheck .upperModel inst.oracle
          ((sourcePhaseAData inst M D n).y k)
          ((sourcePhaseAData inst M D n).x (k + 1)),
          by simpa [hguards] using source_phaseA_guard_mem inst M D n k hk,
          rfl, rfl, rfl⟩
      · intro i hi j hj
        exact ⟨exactGuardCheck .interpolation inst.oracle
          ((sourcePhaseBData inst M n (sourceU inst M n)).u i)
          ((sourcePhaseBData inst M n (sourceU inst M n)).u j),
          by simpa [hguards] using source_interpolation_guard_mem inst M n i j hi hj,
          rfl, rfl, rfl⟩
    · rcases hR with ⟨on, hr, rest⟩
      rw [hr] at hout
      cases hout
  · intro terminal hout
    rcases hshape with hA | hI | hT | hS | hR
    · rcases hA with ⟨r, hr, g, hledger, rest⟩
      rw [hledger.1] at hout
      cases hout
    · rcases hI with ⟨g, hledger, rest⟩
      rw [hledger.1] at hout
      cases hout
    · rcases hT with ⟨g, hledger, rest⟩
      rw [hledger.1] at hout
      cases hout
    · rcases hS with ⟨on, hs, rest⟩
      rw [hs] at hout
      cases hout
    · rcases hR with ⟨on, hr, hon, htrace, hguards, hall, hn⟩
      have heq : on = terminal := by rw [hr] at hout; injection hout
      subst terminal
      refine ⟨by simpa [hlists.1] using htrace, ?_,
        by simpa [hlists.2] using hguards, ?_, ?_, ?_⟩
      · simpa [sourcePhaseBData, sourceU] using hon
      · intro k hk
        exact ⟨exactGuardCheck .upperModel inst.oracle
          ((sourcePhaseAData inst M D n).y k)
          ((sourcePhaseAData inst M D n).x (k + 1)),
          by simpa [hguards] using source_phaseA_guard_mem inst M D n k hk,
          rfl, rfl, rfl⟩
      · intro i hi j hj
        exact ⟨exactGuardCheck .interpolation inst.oracle
          ((sourcePhaseBData inst M n (sourceU inst M n)).u i)
          ((sourcePhaseBData inst M n (sourceU inst M n)).u j),
          by simpa [hguards] using source_interpolation_guard_mem inst M n i j hi hj,
          rfl, rfl, rfl⟩
      · exact ⟨sourceTerminalGuard inst M n, by
          rw [hguards]
          simp [sourceGuardSchedule], rfl, rfl, rfl⟩
end V7.Stage1E03
