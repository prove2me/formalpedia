-- Prove2me | solution 1 for CrossLayerControl.ECCA.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T05:06:25.889589+00:00
-- url     : https://prove2.me/submissions/560fe2ea-cd79-4462-a062-f524dfd3e205

import Mathlib

open MeasureTheory Filter Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ t, m t ≤ mΩ)
    (Lt x y : ℕ → Ω → ℝ) (hL : ∀ t ω, 0 ≤ Lt t ω) (hLi : ∀ t, Integrable (Lt t) Pr)
    (hx : ∀ t, Integrable (x t) Pr) (hy : ∀ t, Integrable (y t) Pr)
    (hdrift : ∀ t, condExp (m t) Pr (fun ω => Lt (t + 1) ω - Lt t ω) ≤ᵐ[Pr]
      fun ω => condExp (m t) Pr (y t) ω - condExp (m t) Pr (x t) ω) :
    limsup (fun t : ℕ => (((t : ℝ)⁻¹ * ∑ τ ∈ Finset.range t, ∫ ω, x τ ω ∂Pr : ℝ) : EReal)) atTop ≤
      limsup (fun t : ℕ => (((t : ℝ)⁻¹ * ∑ τ ∈ Finset.range t, ∫ ω, y τ ω ∂Pr : ℝ) : EReal))
        atTop ∧
    liminf (fun t : ℕ => (((t : ℝ)⁻¹ * ∑ τ ∈ Finset.range t, ∫ ω, x τ ω ∂Pr : ℝ) : EReal)) atTop ≤
      liminf (fun t : ℕ => (((t : ℝ)⁻¹ * ∑ τ ∈ Finset.range t, ∫ ω, y τ ω ∂Pr : ℝ) : EReal))
        atTop := by
  have _ := hx
  have _ := hy
  have hstep : ∀ τ : ℕ,
      (∫ ω, Lt (τ + 1) ω ∂Pr) - (∫ ω, Lt τ ω ∂Pr) ≤
        (∫ ω, y τ ω ∂Pr) - (∫ ω, x τ ω ∂Pr) := by
    intro τ
    have hint_mono := integral_mono_ae integrable_condExp
      (integrable_condExp.sub integrable_condExp) (hdrift τ)
    dsimp only [Pi.sub_apply] at hint_mono
    have hlhs : ∫ ω, condExp (m τ) Pr (fun ω => Lt (τ + 1) ω - Lt τ ω) ω ∂Pr =
        (∫ ω, Lt (τ + 1) ω ∂Pr) - (∫ ω, Lt τ ω ∂Pr) := by
      rw [integral_condExp (hm τ),
        integral_sub (f := Lt (τ + 1)) (g := Lt τ) (hLi (τ + 1)) (hLi τ)]
    have hrhs : ∫ ω, (condExp (m τ) Pr (y τ) ω - condExp (m τ) Pr (x τ) ω) ∂Pr =
        (∫ ω, y τ ω ∂Pr) - (∫ ω, x τ ω ∂Pr) := by
      rw [integral_sub (f := condExp (m τ) Pr (y τ)) (g := condExp (m τ) Pr (x τ))
        integrable_condExp integrable_condExp,
        integral_condExp (hm τ), integral_condExp (hm τ)]
    linarith [hlhs, hrhs, hint_mono]
  have htele : ∀ t : ℕ,
      ∑ τ ∈ Finset.range t, ∫ ω, x τ ω ∂Pr ≤
        (∑ τ ∈ Finset.range t, ∫ ω, y τ ω ∂Pr) + ∫ ω, Lt 0 ω ∂Pr := by
    intro t
    have hsum := Finset.sum_le_sum (s := Finset.range t) fun τ _ => hstep τ
    have hlhs : ∑ τ ∈ Finset.range t, ((∫ ω, Lt (τ + 1) ω ∂Pr) - (∫ ω, Lt τ ω ∂Pr)) =
        (∫ ω, Lt t ω ∂Pr) - (∫ ω, Lt 0 ω ∂Pr) :=
      Finset.sum_range_sub (fun τ => ∫ ω, Lt τ ω ∂Pr) t
    have hrhs : ∑ τ ∈ Finset.range t, ((∫ ω, y τ ω ∂Pr) - (∫ ω, x τ ω ∂Pr)) =
        (∑ τ ∈ Finset.range t, ∫ ω, y τ ω ∂Pr) - (∑ τ ∈ Finset.range t, ∫ ω, x τ ω ∂Pr) :=
      Finset.sum_sub_distrib (s := Finset.range t)
        (f := fun τ => ∫ ω, y τ ω ∂Pr) (g := fun τ => ∫ ω, x τ ω ∂Pr)
    have hLt_nn : 0 ≤ ∫ ω, Lt t ω ∂Pr := integral_nonneg (hL t)
    linarith
  let u : ℕ → EReal := fun t => (((t : ℝ)⁻¹ * ∑ τ ∈ Finset.range t, ∫ ω, x τ ω ∂Pr : ℝ) : EReal)
  let v : ℕ → EReal := fun t => (((t : ℝ)⁻¹ * ∑ τ ∈ Finset.range t, ∫ ω, y τ ω ∂Pr : ℝ) : EReal)
  let w : ℕ → EReal := fun t => (((t : ℝ)⁻¹ * ∫ ω, Lt 0 ω ∂Pr : ℝ) : EReal)
  have hu_le : u ≤ᶠ[atTop] v + w := by
    refine Filter.eventually_atTop.mpr ⟨1, fun t _ => ?_⟩
    have hle_real : (t : ℝ)⁻¹ * ∑ τ ∈ Finset.range t, ∫ ω, x τ ω ∂Pr ≤
        (t : ℝ)⁻¹ * ∑ τ ∈ Finset.range t, ∫ ω, y τ ω ∂Pr +
          (t : ℝ)⁻¹ * ∫ ω, Lt 0 ω ∂Pr := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (htele t) (inv_nonneg.mpr (Nat.cast_nonneg t))
    exact (EReal.coe_le_coe_iff.mpr hle_real).trans_eq (EReal.coe_add _ _)
  have hw_tendsto : Tendsto w atTop (𝓝 (0 : EReal)) := by
    have hreal : Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * ∫ ω, Lt 0 ω ∂Pr) atTop (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using h0.mul_const (∫ ω, Lt 0 ω ∂Pr)
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
  have hw_sup : limsup w atTop = 0 := hw_tendsto.limsup_eq
  refine ⟨?_, ?_⟩
  · calc limsup u atTop
        ≤ limsup (v + w) atTop := limsup_le_limsup hu_le
      _ ≤ limsup v atTop + limsup w atTop :=
          EReal.limsup_add_le (Or.inr (by rw [hw_sup]; exact EReal.zero_ne_top))
            (Or.inr (by rw [hw_sup]; exact EReal.zero_ne_bot))
      _ = limsup v atTop := by rw [hw_sup, add_zero]
  · calc liminf u atTop
        ≤ liminf (w + v) atTop :=
          liminf_le_liminf (by filter_upwards [hu_le] with t ht; simpa [add_comm] using ht)
      _ ≤ limsup w atTop + liminf v atTop :=
          EReal.liminf_add_le (Or.inl (by rw [hw_sup]; exact EReal.zero_ne_bot))
            (Or.inl (by rw [hw_sup]; exact EReal.zero_ne_top))
      _ = liminf v atTop := by rw [hw_sup, zero_add]
