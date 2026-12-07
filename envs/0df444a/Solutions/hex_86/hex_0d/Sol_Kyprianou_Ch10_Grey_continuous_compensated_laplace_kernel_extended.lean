-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.continuous_compensated_laplace_kernel_extended
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:49:54.706662+00:00
-- url     : https://prove2.me/submissions/ed174832-3458-4397-bbb5-fc786ccd3ef8

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Asymptotics.Lemmas

open Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false

private theorem exp_quadratic_ratio :
    Tendsto (fun z : ℝ => (Real.exp z - 1 - z) / z ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1/2)) := by
  have H := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have h : Tendsto (fun z : ℝ => (Real.exp z - (1 + z + z^2/2)) / z^2)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    convert H using 1
    ext z
    congr 1
    norm_num [Finset.sum_range_succ]
  have hh := h.add tendsto_const_nhds (b := (1/2:ℝ))
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with z hz
  have hz' : z ≠ 0 := hz
  field_simp
  ring

private theorem exp_neg_secant_ratio :
    Tendsto (fun z : ℝ => (1 - Real.exp (-z)) / z)
      (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  have h := ((hasDerivAt_id (0:ℝ)).neg.exp).tendsto_slope_zero
  have h' : Tendsto (fun z : ℝ => z⁻¹ * (Real.exp (-z) - 1)) (𝓝[≠] (0:ℝ)) (𝓝 (-1)) := by
    simpa only [smul_eq_mul, zero_add, id_eq, Pi.neg_apply, neg_zero, Real.exp_zero, one_mul] using h
  convert h'.neg using 1
  · ext z
    rw [div_eq_mul_inv]
    ring
  · simp

private theorem compensated_laplace_kernel_at_origin (q : ℝ) (hq : 0 < q) :
    Tendsto (fun z : ℝ =>
      (Real.exp (-(q*z)) - 1 + q * (1-Real.exp (-z))) / (1-Real.exp (-z))^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (q*(q-1)/2)) := by
  have harg (a : ℝ) (ha : a ≠ 0) :
      Tendsto (fun z => a*z) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hcont : Continuous (fun z : ℝ => a*z) := by fun_prop
      simpa only [mul_zero] using hcont.continuousAt (x := (0:ℝ)) |>.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with z hz
      exact mul_ne_zero ha hz
  have hq1 := exp_quadratic_ratio.comp (harg (-q) (neg_ne_zero.mpr hq.ne'))
  have h1 := exp_quadratic_ratio.comp (harg (-1) (by norm_num))
  have hh := ((hq1.const_mul (q^2)).sub (h1.const_mul q)).div
    (exp_neg_secant_ratio.pow 2) (by norm_num)
  convert hh.congr' ?_ using 1
  · ring
  · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with z hz
    have hz' : z ≠ 0 := hz
    have he : 1 - Real.exp (-z) ≠ 0 := by
      intro h
      have hh' : Real.exp (-z) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      exact hz' (by linarith [Real.exp_injective hh'])
    dsimp [Function.comp_def]
    field_simp
    ring

private theorem compensated_laplace_kernel_at_infinity (q : ℝ) (hq : 0 < q) :
    Tendsto (fun z : ℝ =>
      (Real.exp (-(q*z)) - 1 + q * (1-Real.exp (-z))) / (1-Real.exp (-z))^2)
      atTop (𝓝 (q-1)) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  have hq' : Tendsto (fun z : ℝ => Real.exp (-(q*z))) atTop (𝓝 0) :=
    h.comp (tendsto_id.const_mul_atTop hq)
  have he := ((hq'.sub_const 1).add ((h.const_sub 1).const_mul q)).div
    ((h.const_sub 1).pow 2) (by norm_num)
  change Tendsto (fun z : ℝ =>
    (Real.exp (-(q*z)) - 1 + q * (1-Real.exp (-z))) / (1-Real.exp (-z))^2)
      atTop (𝓝 ((0 - 1 + q * (1 - 0)) / (1 - 0)^2)) at he
  rwa [show ((0 - 1 + q * (1 - 0)) / (1 - 0)^2) = q - 1 by ring] at he


theorem solution (q : ℝ) (hq : 0 < q) :
    Continuous (fun z : ℝ≥0∞ => if z = 0 then q*(q-1)/2 else if z = ⊤ then q-1 else
      (Real.exp (-(q*z.toReal)) - 1 + q * (1-Real.exp (-z.toReal))) / (1-Real.exp (-z.toReal))^2) := by
  let g : ℝ → ℝ := fun x =>
    (Real.exp (-(q*x)) - 1 + q * (1-Real.exp (-x))) / (1-Real.exp (-x))^2
  let G : ℝ≥0∞ → ℝ := fun z => if z = 0 then q*(q-1)/2 else if z = ⊤ then q-1 else g z.toReal
  change Continuous G
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [continuousAt_iff_punctured_nhds, show G 0 = q*(q-1)/2 by simp [G]]
    have hf : Tendsto ENNReal.toReal (𝓝[≠] (0 : ℝ≥0∞)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({0} : Set ℝ≥0∞)ᶜ))
      · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ≥0∞)ᶜ),
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ENNReal.zero_lt_top)] with y hy hyt
        have hn : y ≠ 0 := hy
        exact (ENNReal.toReal_pos hn (show y < (⊤ : ℝ≥0∞) from hyt).ne).ne'
    apply ((compensated_laplace_kernel_at_origin q hq).comp hf).congr'
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ≥0∞)ᶜ),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ENNReal.zero_lt_top)] with y hy hyt
    have hn : y ≠ 0 := hy
    simp [G, g, hn, (show y < (⊤ : ℝ≥0∞) from hyt).ne, Function.comp_def]
  · by_cases ht : z = ⊤
    · subst z
      rw [continuousAt_iff_punctured_nhds, show G ⊤ = q-1 by simp [G]]
      have hf : Tendsto ENNReal.toReal (𝓝[≠] (⊤ : ℝ≥0∞)) atTop := by
        apply tendsto_atTop.mpr
        intro a
        have hm : (ENNReal.ofReal (max a 0)) < ⊤ := ENNReal.ofReal_lt_top
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hm),
          self_mem_nhdsWithin (s := ({⊤} : Set ℝ≥0∞)ᶜ)] with y hy hyt
        have hn : y ≠ ⊤ := hyt
        refine (le_max_left a 0).trans ?_
        rw [← ENNReal.toReal_ofReal (le_max_right a 0)]
        exact ENNReal.toReal_mono hn hy.le
      apply ((compensated_laplace_kernel_at_infinity q hq).comp hf).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ENNReal.zero_lt_top),
        self_mem_nhdsWithin (s := ({⊤} : Set ℝ≥0∞)ᶜ)] with y hy hyt
      have hn : y ≠ ⊤ := hyt
      simp [G, g, (show (0 : ℝ≥0∞) < y from hy).ne', hn, Function.comp_def]
    · have hp : 0 < z.toReal := ENNReal.toReal_pos hz ht
      have hd : (1 - Real.exp (-z.toReal))^2 ≠ 0 := by
        have h : Real.exp (-z.toReal) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp)
        exact pow_ne_zero _ (sub_ne_zero.mpr h.ne')
      have hg : ContinuousAt g z.toReal := by
        unfold g
        have hN : Continuous (fun x : ℝ =>
          Real.exp (-(q*x)) - 1 + q * (1-Real.exp (-x))) := by fun_prop
        have hD : Continuous (fun x : ℝ => (1-Real.exp (-x))^2) := by fun_prop
        exact hN.continuousAt.div hD.continuousAt hd
      have hc := hg.comp (ENNReal.continuousAt_toReal ht)
      have he : g ∘ ENNReal.toReal =ᶠ[𝓝 z] G := by
        filter_upwards [Ioi_mem_nhds (pos_iff_ne_zero.mpr hz), Iio_mem_nhds (lt_top_iff_ne_top.mpr ht)] with y hy hyt
        simp [G, (show (0 : ℝ≥0∞) < y from hy).ne', (show y < (⊤ : ℝ≥0∞) from hyt).ne, Function.comp_def]
      exact hc.congr he
