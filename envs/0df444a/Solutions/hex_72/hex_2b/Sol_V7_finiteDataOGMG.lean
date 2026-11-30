-- Prove2me | solution 1 for V7.finiteDataOGMG
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:37:45.889462+00:00
-- url     : https://prove2.me/submissions/09efd3bb-7761-4586-9c44-6f67ed6d244a

import Definitions.hex_af.hex_df.Def_V7_Proofs_Anchor
import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Definitions.hex_86.hex_d9.Def_V7_Proofs_Euclidean
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_bc.hex_5e.Thm_O3_finiteDataOGMG
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_56.hex_30.Thm_O3_interpolationGuard_holds_iff
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
import Theorems.hex_f1.hex_a0.Thm_O3_ogmgAllInterpolationGuardsHold_iff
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
import Theorems.hex_d4.hex_0d.Thm_O3_ogmgTerminalDescentCheck_source_iff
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


section
set_option autoImplicit true
open scoped BigOperators
namespace V7
private theorem theta_eq_stage9 (data : OGMGData d n)
    (hdyn : OGMGDynamics data) :
    ∀ i ≤ n, data.theta i = O3.stage9Theta n i := by
  rcases hdyn with ⟨hn, hM, hthetaN, hu0, hvm1, hthetaOrd,
    htheta0, hrec, hvn⟩
  have hend : data.theta n = O3.stage9Theta n n := by
    rw [hthetaN, O3.stage9Theta_endpoint hn]
  have hpos : ∀ i, 1 ≤ i → i ≤ n →
      data.theta i = O3.stage9Theta n i := by
    intro i hi hin
    refine Nat.decreasingInduction' (P := fun j =>
      data.theta j = O3.stage9Theta n j) (m := i) (n := n) ?_ hin hend
    intro k hkn hik ih
    have hk1 : 1 ≤ k := le_trans hi hik
    have hdata := hthetaOrd k hk1 hkn
    rw [hdata, ih]
    rw [O3.stage9Theta_of_pos (by omega : 0 < k),
      O3.stage9Theta_of_pos (by omega : 0 < k + 1)]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, O3.ogmgThetaTail]
    rfl
  intro i hin
  by_cases hi0 : i = 0
  · subst i
    rw [htheta0, hpos 1 (by omega) hn]
    rw [O3.stage9Theta_zero, O3.ogmgThetaZero,
      O3.stage9Theta_of_pos (by omega : 0 < (1 : ℕ))]
    rfl
  · exact hpos i (Nat.one_le_iff_ne_zero.mpr hi0) hin
private theorem ogmg_data_eq_source (data : OGMGData d n)
    (hdyn : OGMGDynamics data) :
    let cfg := O3.stage9ExecutionConfig n data.oracle data.M data.U
    (∀ i ≤ n, data.u i = (O3.ogmgState cfg i).current) ∧
    (∀ i ≤ n, data.v i = O3.ogmgV cfg i) := by
  let cfg := O3.stage9ExecutionConfig n data.oracle data.M data.U
  have htheta := theta_eq_stage9 data hdyn
  rcases hdyn with ⟨hn, hMpos, hthetaN, hu0, hvm1, hthetaOrd,
    htheta0, hrec, hvn⟩
  have hM : data.M ≠ 0 := hMpos.ne'
  have hstate : ∀ i ≤ n,
      data.u i = (O3.ogmgState cfg i).current ∧
      (if i = 0 then data.vMinusOne else data.v (i - 1)) =
        (O3.ogmgState cfg i).previousV := by
    intro i hin
    induction i with
    | zero =>
        constructor
        · simpa [cfg, O3.stage9ExecutionConfig] using hu0
        · simpa [cfg, O3.stage9ExecutionConfig] using hvm1
    | succ k ih =>
        have hkn : k < n := by omega
        have hprev := ih (by omega)
        have hstep := hrec k hkn
        have hv : data.v k = O3.ogmgV cfg k := by
          rw [hstep.1, O3.ogmgV_eq, hprev.1]
          simp only [cfg, O3.stage9ExecutionConfig, O3.ogmgGradient_eq]
          rw [inv_eq_one_div]
        constructor
        · rw [hstep.2]
          rw [O3.ogmgState_succ_current]
          simp only [cfg, O3.stage9ExecutionConfig]
          rw [hv, hprev.1, hprev.2, htheta k (by omega),
            htheta (k + 1) (by omega)]
          rfl
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          simpa [hv] using (O3.ogmgState_succ_previousV cfg k).symm
  dsimp only
  constructor
  · intro i hi
    exact (hstate i hi).1
  · intro i hi
    by_cases hin : i < n
    · have hstep := hrec i hin
      rw [hstep.1, O3.ogmgV_eq, (hstate i hi).1]
      simp only [cfg, O3.stage9ExecutionConfig, O3.ogmgGradient_eq]
      rw [inv_eq_one_div]
    · have hieq : i = n := by omega
      subst i
      rw [hvn, O3.ogmgV_eq, (hstate n hi).1]
      simp only [cfg, O3.stage9ExecutionConfig, O3.ogmgGradient_eq]
      rw [inv_eq_one_div]
end V7
end

set_option autoImplicit true
open scoped BigOperators
open V7
namespace V7
theorem _root_.solution : FiniteDataOGMGStatement := by
  intro d n data hass
  rcases hass with ⟨hdyn, hconv, hgrad, hfstar, hmin, hthetaN, hu0,
    hvm1, hthetaOrd, htheta0, hrec, hvn, htrace, htraceEq, hguards,
    hqueried, hterminalV7⟩
  let cfg := O3.stage9ExecutionConfig n data.oracle data.M data.U
  have hsource := ogmg_data_eq_source data hdyn
  have hu := hsource.1
  have hv := hsource.2
  have htheta := theta_eq_stage9 data hdyn
  have hn : 1 ≤ n := hdyn.1
  have hM : 0 < data.M := hdyn.2.1
  have hall : O3.OGMGAllInterpolationGuardsHold cfg := by
    rw [O3.ogmgAllInterpolationGuardsHold_iff]
    intro i j
    have hi : i.val ≤ n := by
      simpa [cfg, O3.stage9ExecutionConfig] using Nat.le_of_lt_succ i.isLt
    have hj : j.val ≤ n := by
      simpa [cfg, O3.stage9ExecutionConfig] using Nat.le_of_lt_succ j.isLt
    have hguard := hguards i hi j hj
    simpa [O3.ogmgInterpolationCheck, O3.interpolationGuard_holds_iff,
      O3.ogmgDataObservation, EuclideanInterpolationGuard, cfg,
      O3.stage9ExecutionConfig, hu i hi, hu j hj,
      O3.ogmgObservation, O3.ogmgGradient,
      O3.PairOracle.observe] using hguard
  have hterminal : (O3.ogmgTerminalDescentCheck cfg).Holds := by
    rw [O3.ogmgTerminalDescentCheck_source_iff cfg (by
      simpa [cfg, O3.stage9ExecutionConfig] using hM)]
    simpa [TerminalDescentGuard, cfg, O3.stage9ExecutionConfig,
      hu n (le_refl n), hv n (le_refl n),
      O3.ogmgTerminalObservation, O3.ogmgObservation, O3.ogmgGradient,
      O3.PairOracle.observe] using hterminalV7
  obtain ⟨xstar, hxvalue, hxmin⟩ := hmin
  have hlower : data.fstar ≤ (O3.ogmgTerminalObservation cfg).value := by
    rw [← hxvalue]
    simpa [cfg, O3.stage9ExecutionConfig, hv n (le_refl n),
      O3.ogmgTerminalObservation,
      O3.PairOracle.observe] using hxmin (data.v n)
  have hold := O3.finiteDataOGMG d data.oracle data.U data.M data.fstar n
    hM hn hall hterminal hlower
  constructor
  · simpa [cfg, O3.stage9ExecutionConfig, hu n (le_refl n),
      htheta 0 (by omega),
      O3.ogmgGradient, O3.ogmgObservation, O3.PairOracle.observe] using hold.1
  · simpa [htheta 0 (by omega)] using hold.2
end V7
