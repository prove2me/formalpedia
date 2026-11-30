-- Prove2me | solution 1 for V7.euclideanGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:19:33.05188+00:00
-- url     : https://prove2.me/submissions/3eaeb168-acaf-4095-aa20-7f29c1f34455

import Definitions.hex_af.hex_df.Def_V7_Proofs_Anchor
import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Definitions.hex_86.hex_d9.Def_V7_Proofs_Euclidean
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
import Theorems.hex_34.hex_db.Thm_O3_euclideanA_increment_pos
import Theorems.hex_1f.hex_70.Thm_O3_euclideanA_nonneg
import Theorems.hex_89.hex_75.Thm_O3_euclideanA_pos_of_one_le
import Theorems.hex_d0.hex_93.Thm_O3_euclideanA_quadratic_lower
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_b6.hex_bd.Thm_O3_euclideanEstimateState_succ_accelerated
import Theorems.hex_69.hex_2b.Thm_O3_euclideanEstimateState_succ_cumulative
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_2f.hex_24.Thm_O3_euclideanGap
import Theorems.hex_80.hex_a1.Thm_O3_euclideanGap_scalar
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_47.hex_4f.Thm_O3_euclideanWeight_equation
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_42.hex_9c.Thm_O3_lpNorm_eq_zero_iff
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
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
import Theorems.hex_fc.hex_10.Thm_O3_pairing_self_eq_lpNorm_two_sq
import Theorems.hex_ec.hex_94.Thm_O3_secantScale_pos
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_01.hex_07.Thm_V7_upperModelGuard_iff_historical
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
private theorem positive_quadratic_root_unique {A a b : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hb : 0 < b)
    (haq : a ^ 2 = A + a) (hbq : b ^ 2 = A + b) : a = b := by
  have hfactor : (a - b) * (a + b - 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfactor with hab | hsum
  · linarith
  · have ha1 : a < 1 := by nlinarith
    have hprod : 0 < a * (1 - a) := mul_pos ha (sub_pos.mpr ha1)
    nlinarith
private theorem euclidean_weights_eq_source (data : EuclideanGapData d m)
    (hdyn : EuclideanGapDynamics data) :
    (∀ k ≤ m, data.A k = O3.euclideanA k) ∧
    (∀ k < m, data.a (k + 1) = O3.euclideanWeight (O3.euclideanA k)) := by
  rcases hdyn with ⟨hM, hA0, hx0, hw0, hrec⟩
  have hA : ∀ k ≤ m, data.A k = O3.euclideanA k := by
    intro k hk
    induction k with
    | zero => simpa using hA0
    | succ k ih =>
        have hkm : k < m := by omega
        rcases hrec k hkm with ⟨ha, hasq, hAnext, hy, hw, hx⟩
        have hAk := ih (by omega)
        have hweightPos := O3.euclideanA_increment_pos k
        have hweightEq := O3.euclideanWeight_equation (O3.euclideanA_nonneg k)
        have hAnonneg := O3.euclideanA_nonneg k
        have haeq : data.a (k + 1) = O3.euclideanWeight (O3.euclideanA k) := by
          rw [hAk] at hasq
          exact positive_quadratic_root_unique hAnonneg ha hweightPos hasq hweightEq
        rw [hAnext, O3.euclideanA_succ, hAk, haeq]
  refine ⟨hA, ?_⟩
  intro k hk
  rcases hrec k hk with ⟨ha, hasq, hAnext, hy, hw, hx⟩
  have hAk := hA k (by omega)
  have hweightPos := O3.euclideanA_increment_pos k
  have hweightEq := O3.euclideanWeight_equation (O3.euclideanA_nonneg k)
  have hAnonneg := O3.euclideanA_nonneg k
  rw [hAk] at hasq
  exact positive_quadratic_root_unique hAnonneg ha hweightPos hasq hweightEq
private theorem euclidean_data_eq_source (data : EuclideanGapData d m)
    (P : O3.AdmissibleInstance d 2)
    (horacle : P.oracle = data.inst.oracle) (hx0P : P.x0 = data.x0)
    (hMP : P.L = data.inst.L) (heps : P.eps = 1)
    (hdyn : EuclideanGapDynamics data) :
    (∀ k ≤ m,
      data.x k = (O3.euclideanEstimateState P data.M k).accelerated ∧
      data.w k = O3.euclideanEstimateMinimizer P data.M k) ∧
    (∀ k < m, data.y k = O3.euclideanEstimateQuery P data.M k) := by
  rcases hdyn with ⟨hM, hA0, hxzero, hwzero, hrec⟩
  have hweights := euclidean_weights_eq_source data
    ⟨hM, hA0, hxzero, hwzero, hrec⟩
  have hA := hweights.1
  have ha := hweights.2
  have hgradP : P.grad = data.inst.oracle.gradient := by
    have h := congrArg O3.PairOracle.gradient horacle
    simpa [O3.AdmissibleInstance.oracle] using h
  have hcum : ∀ k,
      (O3.euclideanEstimateState P data.M k).cumulativeGradient =
        fun j => ∑ i ∈ Finset.range k,
          O3.euclideanWeight (O3.euclideanA i) *
            P.grad (O3.euclideanEstimateQuery P data.M i) j := by
    intro k
    induction k with
    | zero =>
        funext j
        simp [O3.euclideanEstimateState]
    | succ k ih =>
        rw [O3.euclideanEstimateState_succ_cumulative, ih]
        funext j
        simp [Finset.sum_range_succ, O3.euclideanEstimateObservation,
          O3.AdmissibleInstance.oracle, O3.PairOracle.observe]
  have hstateAll : ∀ k ≤ m,
      (data.x k = (O3.euclideanEstimateState P data.M k).accelerated ∧
       data.w k = O3.euclideanEstimateMinimizer P data.M k) ∧
      (∀ i < k, data.y i = O3.euclideanEstimateQuery P data.M i) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨?_, by intro i hi; omega⟩
        constructor
        · simpa [O3.euclideanEstimateState, hx0P] using hxzero
        · simpa [O3.euclideanEstimateMinimizer,
            O3.euclideanEstimateState,
            O3.Stage8EuclideanMinimizer.euclideanPsiMinimizer,
            hx0P] using hwzero
    | succ k ih =>
        have hkm : k < m := by omega
        have hprevAll := ih (by omega)
        have hprev := hprevAll.1
        rcases hrec k hkm with ⟨hapos, hasq, hAnext, hy, hw, hx⟩
        have hAk := hA k (by omega)
        have hAn := hA (k + 1) (by omega)
        have hak := ha k hkm
        have hApos : 0 < data.A (k + 1) := by
          rw [hAn]
          exact O3.euclideanA_pos_of_one_le (by omega)
        have hyEq : data.y k = O3.euclideanEstimateQuery P data.M k := by
          rw [hy]
          simp only [O3.euclideanEstimateQuery, O3.euclideanBarycenter]
          rw [hAk, hAn, hak, hprev.1, hprev.2]
          rw [O3.euclideanA_succ]
          funext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hApos.ne']
        have hwEq : data.w (k + 1) =
            O3.euclideanEstimateMinimizer P data.M (k + 1) := by
          rw [hw]
          simp only [O3.euclideanEstimateMinimizer,
            O3.Stage8EuclideanMinimizer.euclideanPsiMinimizer, hcum]
          rw [hx0P]
          rw [one_div]
          congr 1
          funext j
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp [hM.ne']
          apply Finset.sum_congr rfl
          intro i hi
          have him : i < k + 1 := Finset.mem_range.mp hi
          rw [ha i (by omega)]
          have hyi := if hik : i = k then by simpa [hik] using hyEq
            else hprevAll.2 i (by omega)
          rw [hyi, ← hgradP]
        refine ⟨?_, ?_⟩
        · constructor
          · rw [hx]
            rw [O3.euclideanEstimateState_succ_accelerated]
            simp only [O3.euclideanBarycenter]
            rw [hAk, hAn, hak, hprev.1, hwEq]
            rw [O3.euclideanA_succ]
            funext j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hApos.ne']
          · exact hwEq
        · intro i hi
          by_cases hik : i = k
          · simpa [hik] using hyEq
          · exact hprevAll.2 i (by omega)
  have hstate : ∀ k ≤ m,
      data.x k = (O3.euclideanEstimateState P data.M k).accelerated ∧
      data.w k = O3.euclideanEstimateMinimizer P data.M k :=
    fun k hk => (hstateAll k hk).1
  refine ⟨hstate, ?_⟩
  intro k hk
  rcases hrec k hk with ⟨_, _, _, hy, _, _⟩
  rw [hy]
  simp only [O3.euclideanEstimateQuery, O3.euclideanBarycenter]
  rw [hA k (by omega), hA (k + 1) (by omega), ha k hk,
    (hstate k (by omega)).1, (hstate k (by omega)).2]
  rw [O3.euclideanA_succ]
  have hApos : 0 < data.A (k + 1) := by
    rw [hA (k + 1) (by omega)]
    exact O3.euclideanA_pos_of_one_le (by omega)
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hApos.ne']
private theorem positive_fstar_eq_minimizer (inst : PositiveInstance p d x0)
    {xstar : Point d} (hxstar : xstar ∈ MinimizerSet inst.oracle) :
    inst.fstar = inst.oracle.value xstar := by
  have himage : inst.oracle.value '' MinimizerSet inst.oracle =
      {inst.oracle.value xstar} := by
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hxy := hxstar y
      have hyx := hy xstar
      simp only [Set.mem_singleton_iff]
      exact le_antisymm hyx hxy
    · intro hr
      simp only [Set.mem_singleton_iff] at hr
      subst r
      exact ⟨xstar, hxstar, rfl⟩
  rw [PositiveInstance.fstar, himage]
  simp
private theorem positive_radius_nonneg (inst : PositiveInstance p d x0) :
    0 ≤ inst.R := by
  rw [PositiveInstance.R, minimizerDistance, O3.minimizerDistance]
  apply le_csInf (inst.minimizerNonempty.image _)
  intro r hr
  rcases hr with ⟨x, hx, rfl⟩
  exact O3.lpNorm_nonneg p (x - x0)
end V7
end

set_option autoImplicit true
open scoped BigOperators
open V7
namespace V7
theorem _root_.solution : EuclideanGapStatement := by
  intro d m data hass
  rcases hass with ⟨hdyn, hDR, hxzero, hwzero, hrec, htrace, htraceEq,
    hguards, hAm⟩
  have hweights := euclidean_weights_eq_source data hdyn
  have hA := hweights.1
  have hm : 1 ≤ m := by
    by_contra hnot
    have hm0 : m = 0 := by omega
    subst m
    have hA0 := hdyn.2.1
    linarith
  have hR0 : 0 ≤ data.inst.R := by
    exact positive_radius_nonneg data.inst
  have hD0 : 0 ≤ data.D := hR0.trans hDR
  have hmiddle : data.M * data.D ^ (2 : ℕ) / (2 * data.A m) ≤
      2 * data.M * data.D ^ (2 : ℕ) / ((m : ℝ) + 1) ^ (2 : ℕ) := by
    apply O3.euclideanGap_scalar data.M data.D
      (data.M * data.D ^ (2 : ℕ) / (2 * data.A m)) (data.A m) m
      hdyn.1 hD0 hm
    · simpa [hA m (le_refl m)] using O3.euclideanA_quadratic_lower hm
    · exact le_rfl
  obtain ⟨xstar, hxstar⟩ := data.inst.minimizerNonempty
  have hfstar := positive_fstar_eq_minimizer data.inst hxstar
  by_cases hz : ∃ z, data.inst.oracle.gradient z ≠
      data.inst.oracle.gradient data.x0
  · obtain ⟨z, hz⟩ := hz
    have hzx : z ≠ data.x0 := by
      intro h
      exact hz (congrArg data.inst.oracle.gradient h)
    let M0 := O3.secantScale 2 2 data.inst.oracle.gradient data.x0 z
    let P : O3.AdmissibleInstance d 2 :=
      { f := data.inst.oracle.value
        grad := data.inst.oracle.gradient
        L := data.inst.L
        eps := 1
        x0 := data.x0
        z0 := z
        M0 := M0
        p_gt_one := by norm_num
        L_pos := data.inst.L_pos
        eps_pos := by norm_num
        gradient_spec := data.inst.coordinateGradient
        convex := data.inst.convex
        minimizer_nonempty := data.inst.minimizerNonempty
        smooth := by
          simpa [IsLpSmooth, conjugateExponent, O3.conjugateExponent] using
            data.inst.smooth
        secant := ⟨hzx, hz, by
          norm_num [M0, O3.secantScale, O3.conjugateExponent,
            Real.conjExponent],
          O3.secantScale_pos hzx hz⟩ }
    have horacle : P.oracle = data.inst.oracle := rfl
    have hmap := euclidean_data_eq_source data P horacle rfl rfl rfl hdyn
    have haccept : O3.EuclideanEstimateAccepted P data.M m := by
      intro k hk
      have hg := hguards k hk
      have hold := (upperModelGuard_iff_historical 2 data.M data.inst.oracle
        (data.y k) (data.x (k + 1))).mp hg
      simpa [O3.euclideanEstimateGuard, O3.euclideanEstimateObservation,
        O3.AdmissibleInstance.oracle, O3.PairOracle.observe, horacle,
        hmap.2 k hk, (hmap.1 (k + 1) (by omega)).1] using hold
    have hgap := (O3.euclideanGap d P data.M data.D m hdyn.1 hm haccept
      (by simpa [P, O3.AdmissibleInstance.radius,
        PositiveInstance.R, minimizerDistance] using hDR)).2 xstar hxstar
    refine ⟨?_, hmiddle⟩
    rw [hfstar]
    simpa [P, hA m (le_refl m), (hmap.1 m (le_refl m)).1] using hgap.1
  · have hgradMin : data.inst.oracle.gradient xstar = 0 := by
      have hlocal : IsLocalMin data.inst.oracle.value xstar :=
        Filter.Eventually.of_forall hxstar
      have hfd := hlocal.fderiv_eq_zero
      have hp := (data.inst.coordinateGradient xstar).2
        (data.inst.oracle.gradient xstar)
      rw [hfd] at hp
      simp only [ContinuousLinearMap.zero_apply] at hp
      have hpair : pairing (data.inst.oracle.gradient xstar)
          (data.inst.oracle.gradient xstar) = 0 := hp.symm
      have hsq : (lpNorm 2 (data.inst.oracle.gradient xstar)) ^ (2 : ℕ) = 0 := by
        rw [← O3.pairing_self_eq_lpNorm_two_sq]
        exact hpair
      have hn := O3.lpNorm_nonneg 2 (data.inst.oracle.gradient xstar)
      have hnorm : lpNorm 2 (data.inst.oracle.gradient xstar) = 0 := by nlinarith
      exact (O3.lpNorm_eq_zero_iff (by norm_num)).mp hnorm
    have hgrad0 : ∀ x, data.inst.oracle.gradient x = 0 := by
      intro x
      have hxbase : data.inst.oracle.gradient x =
          data.inst.oracle.gradient data.x0 := by
        by_contra hne
        exact hz ⟨x, hne⟩
      have hminbase : data.inst.oracle.gradient xstar =
          data.inst.oracle.gradient data.x0 := by
        by_contra hne
        exact hz ⟨xstar, hne⟩
      rw [hxbase, ← hminbase, hgradMin]
    have hfirstOrder := O3.Stage3Anchor.firstOrderConvex_of_coordinateGradient
      data.inst.convex data.inst.coordinateGradient
    have hvalue : data.inst.oracle.value (data.x m) =
        data.inst.oracle.value xstar := by
      apply le_antisymm
      · have h := hfirstOrder (data.x m) xstar
        rw [hgrad0] at h
        simpa [pairing, O3.pairing] using h
      · exact hxstar (data.x m)
    have hfirst : data.inst.oracle.value (data.x m) - data.inst.fstar ≤
        data.M * data.D ^ (2 : ℕ) / (2 * data.A m) := by
      rw [hfstar, hvalue]
      have hnon : 0 ≤ data.M * data.D ^ (2 : ℕ) / (2 * data.A m) := by
        exact div_nonneg (mul_nonneg hdyn.1.le (sq_nonneg data.D))
          (mul_nonneg (by norm_num) hAm.le)
      linarith
    exact ⟨hfirst, hmiddle⟩
end V7
