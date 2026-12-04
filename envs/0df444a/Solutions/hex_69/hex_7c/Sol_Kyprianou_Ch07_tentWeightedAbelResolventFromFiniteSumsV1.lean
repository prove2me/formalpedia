-- Prove2me | solution 1 for Kyprianou.Ch07.tentWeightedAbelResolventFromFiniteSumsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:59:34.459156+00:00
-- url     : https://prove2.me/submissions/f82cb1c0-a46a-4294-af6b-bedf6fccbff2

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false
theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (δ r : ℝ)
    (hδ : 0 < δ) (hr0 : 0 ≤ r) (hr : r < 1) :
    let W (θ : ℝ) := δ - |θ|
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, r^n *
      ∫ θ in Icc (-δ) δ, W θ * (charFun M θ ^ n).re) atTop
      (𝓝 (∫ θ in Icc (-δ) δ, W θ * ((1-(r:ℂ)*charFun M θ)⁻¹).re)) := by
  let W (θ : ℝ) := δ-|θ|
  let μ := (volume : Measure ℝ).restrict (Icc (-δ) δ)
  let z (θ : ℝ) : ℂ := (r:ℂ)*charFun M θ
  have hM : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  have hm (n : ℕ) : Continuous (fun θ => W θ * (z θ ^ n).re) := by
    exact (continuous_const.sub continuous_abs).mul
      (Complex.continuous_re.comp ((continuous_const.mul (continuous_charFun (μ := M))).pow n))
  have hi (n : ℕ) : Integrable (fun θ => W θ * (z θ ^ n).re) μ := by
    exact (hm n).continuousOn.integrableOn_compact isCompact_Icc
  have hz (θ : ℝ) : ‖z θ‖ ≤ r := by
    rw [show z θ = (r:ℂ)*charFun M θ from rfl,norm_mul,Complex.norm_real, Real.norm_of_nonneg hr0]
    exact mul_le_of_le_one_right hr0 (norm_charFun_le_one _)
  let G (N : ℕ) (θ : ℝ) : ℝ := ∑ n ∈ Finset.range N, W θ * (z θ ^ n).re
  have hGc (N : ℕ) : Measurable (G N) := Finset.measurable_sum _ fun n _ => (hm n).measurable
  have hB (θ : ℝ) (hθ : θ ∈ Icc (-δ) δ) :
      0 ≤ W θ ∧ W θ ≤ δ := by
    simp only [W]
    exact ⟨sub_nonneg.mpr (abs_le.mpr hθ),sub_le_self _ (abs_nonneg _)⟩
  have hdom (N : ℕ) : ∀ᵐ θ ∂μ, ‖G N θ‖ ≤ δ * (1-r)⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with θ hθ
    have hterm (n : ℕ) : ‖W θ * (z θ ^ n).re‖ ≤ δ*r^n := by
      rw [norm_mul,Real.norm_of_nonneg (hB θ hθ).1,Real.norm_eq_abs]
      apply mul_le_mul (hB θ hθ).2 _ (abs_nonneg _) hδ.le
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz θ) _)
    calc
      _ ≤ ∑ n ∈ Finset.range N, ‖W θ * (z θ ^ n).re‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, δ*r^n := Finset.sum_le_sum fun n _ => hterm n
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hδ.le
        exact ((hasSum_geometric_of_lt_one hr0 hr).summable.sum_le_tsum _
          (fun n _ => pow_nonneg hr0 n)).trans_eq (tsum_geometric_of_lt_one hr0 hr)
  have hpt (θ : ℝ) : Tendsto (fun N => G N θ) atTop
      (𝓝 (W θ * ((1-z θ)⁻¹).re)) := by
    have hgeom := (hasSum_geometric_of_norm_lt_one ((hz θ).trans_lt hr)).tendsto_sum_nat
    have hl := (tendsto_const_nhds (x := W θ)).mul (Complex.continuous_re.continuousAt.tendsto.comp hgeom)
    have he (N : ℕ) : G N θ = W θ * (∑ n ∈ Finset.range N, z θ^n).re := by
      rw [Complex.re_sum,Finset.mul_sum]
    simpa only [he,Function.comp_def] using hl
  have hL := tendsto_integral_of_dominated_convergence (fun _ : ℝ => δ * (1-r)⁻¹)
    (fun n => (hGc n).aestronglyMeasurable) (integrable_const _) hdom (Eventually.of_forall hpt)
  have hEq (N : ℕ) :
      (∫ θ, G N θ ∂μ) = ∑ n ∈ Finset.range N, r^n *
        ∫ θ, W θ * (charFun M θ ^ n).re ∂μ := by
    rw [show (fun θ => G N θ) = fun θ => ∑ n ∈ Finset.range N, W θ * (z θ ^ n).re from rfl,
      integral_finset_sum _ (fun n _ => hi n)]
    apply Finset.sum_congr rfl
    intro n hn
    have he (θ : ℝ) : W θ * (z θ ^ n).re = r^n * (W θ * (charFun M θ ^n).re) := by
      simp only [z,mul_pow,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    simp_rw [he,integral_const_mul]
  simpa only [hEq] using hL
