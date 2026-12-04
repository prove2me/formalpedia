-- Prove2me | solution 1 for Kyprianou.Ch07.recurrentDiscreteGreenForcesAbelMassDivergenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:16:46.129385+00:00
-- url     : https://prove2.me/submissions/1cf77466-b15e-426e-9890-c8371bf74930

import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic
import Theorems.hex_ca.hex_8c.Thm_Kyprianou_Ch07_cosineIntegralOfTentWindowV1
import Theorems.hex_69.hex_7c.Thm_Kyprianou_Ch07_tentWeightedAbelResolventFromFiniteSumsV1
import Theorems.hex_f4.hex_d0.Thm_Kyprianou_Ch07_tentSpectralTermEqualsWalkTestV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false
theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hgreen : ∀ a : ℝ, 0 < a →
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => M)) {z | |∑ i, z i| < a}) = ⊤)
    (δ : ℝ) (hδ : 0 < δ) (r : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n ∧ r n < 1) (hrt : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun k => ∫ θ in Icc (-δ) δ, (δ-|θ|)*((1-(r k:ℂ)*charFun M θ)⁻¹).re)
      atTop atTop := by
  let P (n : ℕ) := Measure.pi (fun _ : Fin n => M)
  let S (n : ℕ) (z : Fin n → ℝ) := ∑ i, z i
  let a := Real.pi/δ
  let c := min (δ^2) (4*δ^2/Real.pi^2)
  have ha : 0 < a := div_pos Real.pi_pos hδ
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let f (x : ℝ) := ∫ θ in Icc (-δ) δ, (δ-|θ|)*Real.cos (θ*x)
  have hrep (x : ℝ) :
      f x = if x=0 then δ^2 else 2*(1-Real.cos (δ*x))/x^2 :=
    Kyprianou.Ch07.cosineIntegralOfTentWindowV1 δ x hδ.le
  have hfp (x : ℝ) : 0 ≤ f x := by
    rw [hrep]; split_ifs
    · positivity
    · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _)
  have hfb (x : ℝ) : f x ≤ δ^2 := by
    rw [hrep]; split_ifs with hx
    · exact le_rfl
    · apply (div_le_iff₀ (sq_pos_of_ne_zero hx)).mpr
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := δ*x)]
  have hfc (x : ℝ) (hx : |x|<a) : c ≤ f x := by
    rw [hrep]; split_ifs with h
    · exact min_le_left _ _
    · apply (min_le_right _ _).trans
      apply (le_div_iff₀ (sq_pos_of_ne_zero h)).mpr
      have hh : |δ*x| ≤ Real.pi := by
        rw [abs_mul,abs_of_pos hδ]
        have hp := (lt_div_iff₀ hδ).mp hx
        linarith
      have hf := Real.cos_le_one_sub_mul_cos_sq hh
      calc
        _ = 2*(2/Real.pi^2*(δ*x)^2) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          simpa only [sub_sub_cancel] using sub_le_sub_left hf 1
  have hfm : Measurable f := by
    rw [show f = fun x : ℝ => if x=0 then δ^2 else 2*(1-Real.cos (δ*x))/x^2 from funext hrep]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  let e (n : ℕ) := ∫ z, f (S n z) ∂P n
  have hS (n : ℕ) : Measurable (S n) := by dsimp [S]; fun_prop
  have he0 (n : ℕ) : 0 ≤ e n := integral_nonneg fun _ => hfp _
  have he (n : ℕ) : c*(P n {z | |S n z| < a}).toReal ≤ e n := by
    let A : Set (Fin n → ℝ) := {z | |S n z| < a}
    have hA : MeasurableSet A := measurableSet_lt (continuous_abs.measurable.comp (hS n)) measurable_const
    have hfi : Integrable (fun z => f (S n z)) (P n) :=
      (integrable_const (μ := P n) (δ^2)).mono' (hfm.comp (hS n)).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hfp _)]; exact hfb _)
    change c*(P n A).toReal ≤ ∫ z, f (S n z) ∂P n
    calc
      _ = ∫ z in A, c ∂P n := by rw [setIntegral_const]; simp [Measure.real,smul_eq_mul,mul_comm]
      _ ≤ ∫ z in A, f (S n z) ∂P n := setIntegral_mono_on (integrable_const _).integrableOn
        hfi.integrableOn hA (fun z hz => hfc _ hz)
      _ ≤ _ := setIntegral_le_integral hfi (Eventually.of_forall (fun z => hfp _))
  have hs(n : ℕ) : ENNReal.ofReal c * P n {z | |S n z| < a} ≤ ENNReal.ofReal (e n) := by
    have hh := ENNReal.ofReal_le_ofReal (he n)
    rwa [ENNReal.ofReal_mul hc.le,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  have htop : (∑' n : ℕ, ENNReal.ofReal (e (n+1))) = ⊤ := by
    apply top_le_iff.mp
    calc
      ⊤ = ENNReal.ofReal c * (∑' n : ℕ, P (n+1) {z | |S (n+1) z| < a}) := by
        rw [hgreen a ha, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc))]
      _ = ∑' n, ENNReal.ofReal c * P (n+1) {z | |S (n+1) z| < a} := ENNReal.tsum_mul_left.symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun n => hs (n+1)
  have hMany (L : ℝ) : ∃ N : ℕ, L < ∑ n ∈ Finset.range N, e n := by
    have hconv := ENNReal.tendsto_nat_tsum (f := fun n : ℕ => ENNReal.ofReal (e (n+1)))
    rw [htop] at hconv
    obtain ⟨N,hN⟩ := (hconv.eventually (eventually_gt_nhds (ENNReal.ofReal_lt_top (r := L)))).exists
    have hN' : L < ∑ n ∈ Finset.range N, e (n+1) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => he0 _)] at hN
      exact lt_of_not_ge (fun h => (not_le_of_gt hN) (ENNReal.ofReal_le_ofReal h))
    refine ⟨N+1,hN'.trans_le ?_⟩
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (he0 0)
  have hab (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
      ∑ n ∈ Finset.range N, q^n * e n ≤
      ∫ θ in Icc (-δ) δ, (δ-|θ|)*((1-(q:ℂ)*charFun M θ)⁻¹).re := by
    have ht := Kyprianou.Ch07.tentWeightedAbelResolventFromFiniteSumsV1 M δ q hδ hq0 hq1
    have heq (n : ℕ) :
        (∫ θ in Icc (-δ) δ, (δ-|θ|)*(charFun M θ^n).re) = e n := by
      exact Kyprianou.Ch07.tentSpectralTermEqualsWalkTestV1 M n δ hδ
    simp only [heq] at ht
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop N] with n hn
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hn)
    exact fun i _ _ => mul_nonneg (pow_nonneg hq0 _) (he0 _)
  refine tendsto_atTop.2 fun L => ?_
  obtain ⟨N,hN⟩ := hMany L
  have hNlim : Tendsto (fun k => ∑ n ∈ Finset.range N, r k ^ n * e n)
      atTop (𝓝 (∑ n ∈ Finset.range N, e n)) := by
    have hC : Continuous (fun q : ℝ => ∑ n ∈ Finset.range N, q ^ n * e n) := by fun_prop
    simpa only [Function.comp_def,one_pow,one_mul] using hC.continuousAt.tendsto.comp hrt
  filter_upwards [hNlim.eventually (eventually_gt_nhds hN)] with k hk
  exact hk.le.trans (hab _ (hr k).1 (hr k).2 _)
