-- Prove2me | solution 1 for NetTraffic.PoissonFBM.eq_4_14
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:55:37.143271+00:00
-- url     : https://prove2.me/submissions/5d3fdedb-b6bf-4d8b-a873-a8ccf010a350

import Mathlib
import Definitions.hex_29.hex_1f.Def_NetTraffic_PoissonFBM_Setting

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

lemma eq414_inner (α : ℝ) (hα : 0 < α) (u : ℝ) (hu : 0 < u) :
    IntegrableOn (fun s : ℝ => α * (u + s) ^ (-α - 1)) (Set.Ioi 0) ∧
    ∫ s in Set.Ioi (0 : ℝ), α * (u + s) ^ (-α - 1) = u ^ (-α) := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s : ℝ => -(u + s) ^ (-α))
      (α * (u + x) ^ (-α - 1)) x := by
    intro x hx
    have hpos : 0 < u + x := by simp only [Set.mem_Ici] at hx; linarith
    have := ((hasDerivAt_id x).const_add u).rpow_const (p := -α) (Or.inl hpos.ne')
    exact this.neg.congr_deriv (by simp)
  have hpos' : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ α * (u + x) ^ (-α - 1) := by
    intro x hx
    have : 0 < u + x := by simp only [Set.mem_Ioi] at hx; linarith
    positivity
  have hlim : Tendsto (fun s : ℝ => -(u + s) ^ (-α)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hα).comp (tendsto_atTop_add_const_left atTop u tendsto_id)
    simpa using this.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos' hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos' hlim]
  simp

lemma eq414_shift (α : ℝ) (s : ℝ) :
    ∫ y in Set.Ioc s (1 + s), (y - s) ^ 2 * α * y ^ (-α - 1) =
      ∫ u in Set.Ioc (0 : ℝ) 1, u ^ 2 * α * (u + s) ^ (-α - 1) := by
  rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le zero_le_one]
  have := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ => u ^ 2 * α * (u + s) ^ (-α - 1)) (a := s) (b := 1 + s) s
  simp only [sub_add_cancel, sub_self, add_sub_cancel_right] at this
  exact this

lemma eq414_main (α : ℝ) (h1 : 1 < α) (h2 : α < 2) :
    ∫ s in Set.Ioi (0 : ℝ), ∫ y in Set.Ioc s (1 + s), (y - s) ^ 2 * α * y ^ (-α - 1) =
      1 / (3 - α) := by
  have hα : 0 < α := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => eq414_shift α s)]
  have hin : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ∫ s in Set.Ioi (0 : ℝ), u ^ 2 * α * (u + s) ^ (-α - 1) = u ^ (2 - α) := by
    intro u hu
    simp_rw [mul_assoc]
    rw [integral_const_mul, (eq414_inner α hα u hu.1).2, ← Real.rpow_natCast,
      ← Real.rpow_add hu.1]
    norm_num [sub_eq_add_neg]
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (s u : ℝ) => u ^ 2 * α * (u + s) ^ (-α - 1))
      (((volume : Measure ℝ).restrict (Set.Ioi 0)).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 1))) := by
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry
    fun_prop
  have hint : Integrable (Function.uncurry fun (s u : ℝ) => u ^ 2 * α * (u + s) ^ (-α - 1))
      (((volume : Measure ℝ).restrict (Set.Ioi 0)).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 1))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      simp only [Function.uncurry_apply_pair, mul_assoc]
      exact (eq414_inner α hα u hu.1).1.const_mul _
    · have hr : IntegrableOn (fun u : ℝ => u ^ (2 - α)) (Set.Ioc 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      refine hr.congr_fun (fun u hu => ?_) measurableSet_Ioc
      simp only [Function.uncurry_apply_pair]
      rw [← hin u hu]
      refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
      have : 0 < u + s := by have := hu.1; simp only [Set.mem_Ioi] at hs; linarith
      rw [Real.norm_of_nonneg (by have := hu.1; positivity)]
  rw [integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioc hin,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
  norm_num
  rw [Real.zero_rpow (by linarith)]
  ring

theorem solution
    (Fon : Measure ℝ) [IsProbabilityMeasure Fon] (α : ℝ) (hF : NetTraffic.PoissonStable.HeavyTail Fon α) :
    (1 / NetTraffic.PoissonStable.muOn Fon) * ∫ s in Set.Ioi (0 : ℝ), ∫ y in Set.Ioc s (1 + s),
        (y - s) ^ 2 * α * y ^ (-α - 1) =
      1 / (NetTraffic.PoissonStable.muOn Fon * (3 - α)) := by
  rw [eq414_main α hF.one_lt hF.lt_two, one_div_mul_one_div]
