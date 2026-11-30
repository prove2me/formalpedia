-- Prove2me | solution 1 for Annulus.inner_integral_relDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:21.129046+00:00
-- url     : https://prove2.me/submissions/5b81d479-79de-4a13-b16f-c1ca00ab7307

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (t : ℝ) :
    ∫⁻ s, ENNReal.ofReal (1 / (2 * π * √(1 - (t ^ 2 + s ^ 2)))) =
      (Ioo (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (1 / 2)) t := by
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  swap
  · rw [Set.indicator_of_notMem ht]
    have h0 : ∀ s : ℝ, ENNReal.ofReal (1 / (2 * π * √(1 - (t ^ 2 + s ^ 2)))) = 0 := by
      intro s
      have h1 : 1 ≤ t ^ 2 := by
        simp only [mem_Ioo, not_and_or, not_lt] at ht
        rcases ht with h | h <;> nlinarith
      have h : 1 - (t ^ 2 + s ^ 2) ≤ 0 := by nlinarith
      simp [Real.sqrt_eq_zero'.2 h]
    simp only [h0]
    exact lintegral_zero
  rw [Set.indicator_of_mem ht]
  obtain ⟨ht1, ht2⟩ := ht
  set c := √(1 - t ^ 2) with hc_def
  have hc : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  have hc2 : c ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  let g : ℝ → ℝ := fun s => 1 / (2 * π * √(c ^ 2 - s ^ 2))
  have hfg : ∀ s, 1 / (2 * π * √(1 - (t ^ 2 + s ^ 2))) = g s := by
    intro s; simp only [g, hc2]; ring_nf
  simp_rw [hfg]
  -- `g` vanishes outside `(-c, c)`
  have hsupp : ∀ s ∉ Ioo (-c) c, ENNReal.ofReal (g s) = 0 := by
    intro s hs
    have h : c ^ 2 - s ^ 2 ≤ 0 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hs
      rcases hs with h | h <;> nlinarith
    simp [g, Real.sqrt_eq_zero'.2 h]
  have hind : (fun s => ENNReal.ofReal (g s)) =
      (Ioo (-c) c).indicator (fun s => ENNReal.ofReal (g s)) := by
    funext s
    by_cases hs : s ∈ Ioo (-c) c
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, hsupp s hs]
  rw [hind, lintegral_indicator measurableSet_Ioo]
  -- antiderivative
  let G : ℝ → ℝ := fun s => Real.arcsin (s / c) / (2 * π)
  have hGcont : ContinuousOn G (Icc (-c) c) := by
    apply Continuous.continuousOn
    exact (Real.continuous_arcsin.comp (continuous_id.div_const c)).div_const _
  have hGderiv : ∀ s ∈ Ioo (-c) c, HasDerivAt G (g s) s := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    have h1 : s / c ≠ -1 := by
      intro h; rw [div_eq_iff hc.ne'] at h; linarith
    have h2 : s / c ≠ 1 := by
      intro h; rw [div_eq_iff hc.ne'] at h; linarith
    have hd := ((Real.hasDerivAt_arcsin h1 h2).comp s
      ((hasDerivAt_id s).div_const c)).div_const (2 * π)
    have hnn : 0 ≤ 1 - (s / c) ^ 2 := by
      rw [sub_nonneg, div_pow, div_le_one (by positivity)]; nlinarith
    have key : √(1 - (s / c) ^ 2) * c = √(c ^ 2 - s ^ 2) := by
      have hsq : √(c ^ 2) = c := Real.sqrt_sq hc.le
      calc √(1 - (s / c) ^ 2) * c = √(1 - (s / c) ^ 2) * √(c ^ 2) := by rw [hsq]
        _ = √((1 - (s / c) ^ 2) * c ^ 2) := (Real.sqrt_mul hnn _).symm
        _ = √(c ^ 2 - s ^ 2) := by congr 1; field_simp
    have hfun : G = fun x => (Real.arcsin ∘ fun x => id x / c) x / (2 * π) := rfl
    have hder : g s = 1 / √(1 - (s / c) ^ 2) * (1 / c) / (2 * π) := by
      change 1 / (2 * π * √(c ^ 2 - s ^ 2)) = 1 / √(1 - (s / c) ^ 2) * (1 / c) / (2 * π)
      rw [← key]
      field_simp
    rw [hfun, hder]
    exact hd
  have hgnn : ∀ s ∈ Ioo (-c) c, 0 ≤ g s := fun s _ => by
    simp only [g]; positivity
  have hint : IntegrableOn g (Ioc (-c) c) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hGcont hGderiv hgnn
  have hval : ∫ s in (-c)..c, g s = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hGcont hGderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 hint)]
    simp only [G, neg_div, div_self hc.ne', Real.arcsin_one, Real.arcsin_neg]
    field_simp
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hgnn)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), hval]
end Annulus
