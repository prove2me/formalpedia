-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_dyadic_cash_and_terminal_limits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:54:32.22887+00:00
-- url     : https://prove2.me/submissions/2a361317-e328-49d8-8d80-c019f89d31e0

import Theorems.hex_d6.hex_4b.Thm_LoeffenRenaud2010_Bridges_actual_dyadic_active_geometry
import Theorems.hex_c2.hex_08.Thm_LoeffenRenaud2010_Bridges_strict_dyadic_predecessor_limit
import Theorems.hex_79.hex_7a.Thm_LoeffenRenaud2010_Bridges_actual_cash_predecessor_path_limit
import Theorems.hex_4f.hex_a5.Thm_LoeffenRenaud2010_Bridges_actual_last_cell_terminal_limit
import Theorems.hex_3b.hex_52.Thm_LoeffenRenaud2010_Bridges_real_dominated_path_budget_limits
import Theorems.hex_3e.hex_4e.Thm_LoeffenRenaud2010_Bridges_measurable_nat_indexed_eval
import Theorems.hex_49.hex_db.Thm_LoeffenRenaud2010_Bridges_actual_dyadic_term_integrability
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q x B α : ℝ) (hq : 0 < q) (hx : 0 ≤ x) (hxB : x ≤ B)
    (hα : 0 ≤ α)
    (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D)
    (T : ℝ≥0) (hT : 0 < T) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime 𝓕 (fun z => (σ z : WithTop ℝ≥0)))
    (hsT : ∀ z, σ z ≤ T) (hsR : ∀ z, (σ z : ℝ≥0∞) ≤ ruinTime X x D z)
    (hPre : ∀ z t, t < σ z → x+X.X t z ≤ B)
    (N : ℕ) (c : ℕ → ℝ) :
    let f := fun z => ∑ i ∈ Finset.range N, c i * Real.exp ((i : ℝ)*z)
    let Cash := fun z =>
      (∫⁻ t in paymentTimes (ruinTime X x D z) ∩
        {t | t < (σ z : ℝ) ∨ t = 0},
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D z)).toReal
    let V := fun z => Real.exp (-q*(σ z : ℝ)) * f
      (if σ z = 0 then x-rightLimit D 0 z else riskProcess X x D (σ z) z)
    let u := fun n i : ℕ => (i:ℝ≥0)/(2:ℝ≥0)^n*T
    let m := fun n w => Nat.ceil (((σ w/T : ℝ≥0):ℝ)*(2:ℝ)^n)
    let F := fun n w => α*rightLimit D 0 w+
      ∑ i ∈ Finset.range (m n w-1), α*(Real.exp (-q*(u n (i+1):ℝ)) *
        (rightLimit D (u n (i+1)) w-rightLimit D (u n i) w))
    let G := fun n w => if m n w = 0 then
      Real.exp (-q*(u n 0:ℝ))*f (x+X.X (u n 0) w-rightLimit D (u n 0) w)
      else Real.exp (-q*(u n (m n w):ℝ))*f
        (x+X.X (u n (m n w)) w-rightLimit D (u n (m n w-1)) w)
    Integrable Cash P ∧ Integrable V P ∧
      (∀ n, Integrable (F n) P ∧ Integrable (G n) P) ∧
      Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 (α*(∫ w, Cash w ∂P))) ∧
      Tendsto (fun n => ∫ w, G n w ∂P) atTop (𝓝 (∫ w, V w ∂P)) := by
  intro f Cash V u m F G
  letI : IsProbabilityMeasure P := X.isProbability
  have hf : Continuous f := by dsimp [f]; fun_prop
  let d := fun n : ℕ => (T:ℝ)/(2:ℝ)^n
  have hd0 (n : ℕ) : 0 ≤ d n := by dsimp [d]; positivity
  have hd : Tendsto d atTop (𝓝 0) := by
    have H := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2:ℝ)⁻¹ by positivity) (show (2:ℝ)⁻¹ < 1 by norm_num)
    simpa [d,div_eq_mul_inv,inv_pow] using H.const_mul (T:ℝ)
  let C := fun n w => rightLimit D 0 w+
    ∑ i ∈ Finset.range (m n w-1), Real.exp (-q*(u n (i+1):ℝ)) *
      (rightLimit D (u n (i+1)) w-rightLimit D (u n i) w)
  have geo (n : ℕ) := LoeffenRenaud2010.Bridges.actual_dyadic_active_geometry
    X D x B hD.1 T hT σ hσ hsT hsR hPre n
  have hσm : Measurable σ := by
    apply measurable_of_Iic
    intro t
    change MeasurableSet {w | σ w ≤ t}
    exact 𝓕.le t _ (by simpa only [WithTop.coe_le_coe]
      using hσ.measurableSet_le t)
  have hM (n : ℕ) : Measurable (m n) :=
    Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp
      (hσm.div_const T)).mul measurable_const)
  have hD' := dividendStrategy_rightLimit_adapted_rightCont D hD.1.1
  have hDm (t : ℝ≥0) : Measurable (fun w => rightLimit D t w) :=
    (hD' t).mono (𝓕.rightCont.le t) le_rfl
  have hCm (n : ℕ) : AEStronglyMeasurable (C n) P := by
    apply Measurable.aestronglyMeasurable
    have H (j : ℕ) : Measurable (fun w => rightLimit D 0 w+
      ∑ i ∈ Finset.range (j-1), Real.exp (-q*(u n (i+1):ℝ)) *
        (rightLimit D (u n (i+1)) w-rightLimit D (u n i) w)) := by
      exact (hDm 0).add (Finset.measurable_sum _ (fun i hi =>
        measurable_const.mul ((hDm _).sub (hDm _))))
    exact LoeffenRenaud2010.Bridges.measurable_nat_indexed_eval (m n) (hM n) _ H
  have hCbound (n : ℕ) (w : Ω) : ‖C n w‖ ≤ B := by
    obtain ⟨hU,hU0,_,_,_,hEq,_,hA0,hPost,_,_,hMono⟩ := geo n
    let k := m n w-1
    have hU0' : u n 0 = 0 := hU0
    have hD0 := dividendStrategy_le_rightLimit D hD.1.1 w 0
    rw [hD.1.1.1 w] at hD0
    have hCD : 0 ≤ C n w := by
      change 0 ≤ rightLimit D 0 w+∑ i ∈ Finset.range k, _
      exact add_nonneg hD0 (Finset.sum_nonneg fun i hi =>
        mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hMono w (Nat.le_succ i))))
    rw [Real.norm_eq_abs,abs_of_nonneg hCD]
    have hSum (j : ℕ) : (∑ i ∈ Finset.range j,
      (rightLimit D (u n (i+1)) w-rightLimit D (u n i) w)) =
        rightLimit D (u n j) w-rightLimit D (u n 0) w := by
      induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ,ih]; ring
    have hLe : C n w ≤ rightLimit D (u n k) w := by
      calc
        _ ≤ rightLimit D 0 w+∑ i ∈ Finset.range k,
            (rightLimit D (u n (i+1)) w-rightLimit D (u n i) w) := by
          apply add_le_add_right
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_of_le_one_left (sub_nonneg.mpr (hMono w (Nat.le_succ i)))
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (NNReal.coe_nonneg _)))
        _ = _ := by rw [hSum,hU0']; ring
    refine hLe.trans ?_
    by_cases hm : m n w=0
    · have hK0 : k=0 := by simp [k,hm]
      rw [hK0,hU0']
      linarith [hA0 w]
    · have hp : k < m n w := by dsimp [k]; omega
      have hh := hPost w k hp
      have hh' := hPre w (u n k) ((hEq k w).mp hp)
      linarith
  have hClim (w : Ω) : Tendsto (fun n => C n w) atTop (𝓝 (Cash w)) := by
    by_cases hw : σ w=0
    · have hz (n : ℕ) : m n w=0 := by simp [m,hw]
      have hReg : paymentTimes (ruinTime X x D w) ∩ {t | t < (σ w:ℝ) ∨ t=0} = ({0}:Set ℝ) := by
        ext t; change (0≤t ∧ (t=0 ∨ ENNReal.ofReal t < ruinTime X x D w)) ∧ _ ↔ _
        simp [hw]; grind
      have hM0 := dividendMeasure_singleton_eq_rightLimit_sub D hD.1.1 w 0
      have hn := dividendStrategy_le_rightLimit D hD.1.1 w 0
      rw [hD.1.1.1 w] at hn hM0
      have hCash0 : Cash w=rightLimit D 0 w := by
        dsimp only [Cash]
        rw [hReg,lintegral_singleton]
        have hh : dividendMeasure D w ({0}:Set ℝ) = ENNReal.ofReal (rightLimit D 0 w) := by simpa using hM0
        simp [hh,ENNReal.toReal_ofReal hn]
      simpa only [C,hz,Nat.zero_sub,Finset.range_zero,Finset.sum_empty,add_zero,hCash0]
        using tendsto_const_nhds
    · have hp : 0 < σ w := pos_iff_ne_zero.mpr hw
      obtain ⟨hRound,hA,hB⟩ := LoeffenRenaud2010.Bridges.strict_dyadic_predecessor_limit
        (σ w) T hp hT (hsT w)
      have hLim := (NNReal.continuous_coe.continuousAt.tendsto.comp
        (hA.mono_right nhdsWithin_le_nhds))
      exact LoeffenRenaud2010.Bridges.actual_cash_predecessor_path_limit X D x q hq.le hD.1.1 w
        (σ w) hp (hsR w) u (fun n => (geo n).1) (fun n => (geo n).2.1)
        (fun n => m n w-1) (fun n => (hRound n).2.1) hLim d hd0 hd
        (fun n i hi => by
          rw [← NNReal.coe_sub ((geo n).1 (Nat.le_succ i)),(geo n).2.2.2.1 i]
          exact le_rfl)
  obtain ⟨hCash,hCint,hCashLim⟩ := LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits
    P C Cash (fun _ => B) (integrable_const _) hCm (fun n => ae_of_all _ (hCbound n))
      (ae_of_all _ hClim)
  obtain ⟨hV,hGint,hVlim⟩ := LoeffenRenaud2010.Bridges.actual_dyadic_term_integrability X D hD.1.1
    q x hq.le T hT σ hσ hsT N c
  have hF (n : ℕ) (w : Ω) : F n w = α*C n w := by dsimp [F,C]; rw [mul_add,Finset.mul_sum]
  refine ⟨hCash,hV,fun n => ⟨?_,hGint n⟩,?_,hVlim⟩
  · exact ((hCint n).const_mul α).congr (ae_of_all _ (fun w => (hF n w).symm))
  · simpa only [hF,integral_const_mul] using hCashLim.const_mul α
