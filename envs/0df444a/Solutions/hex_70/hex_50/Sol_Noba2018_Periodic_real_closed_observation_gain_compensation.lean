-- Prove2me | solution 1 for Noba2018.Periodic.real_closed_observation_gain_compensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:31.43548+00:00
-- url     : https://prove2.me/submissions/c6e05328-e79c-424a-96f7-03c92c7cc72b

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_15.hex_01.Thm_Noba2018_Periodic_observation_clock_predictable_compensation
import Theorems.hex_5a.hex_e1.Thm_AvramDividend_Classical_avram_wave3_04_strongAdapted_leftContinuous_predictable
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem real_compensation_of_lintegral_compensation
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) (μ : Measure β) (B : Ω → ℝ) (G : β → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hB : Integrable B P) (hG : Integrable G μ)
    (hB0 : ∀ᵐ ω ∂P, 0 ≤ B ω) (hG0 : ∀ᵐ a ∂μ, 0 ≤ G a)
    (h : (∫⁻ ω, ENNReal.ofReal (B ω) ∂P) =
      ENNReal.ofReal r * ∫⁻ a, ENNReal.ofReal (G a) ∂μ) :
    (∫ ω, B ω ∂P) = r*(∫ a, G a ∂μ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hB hB0,
    ← ofReal_integral_eq_lintegral_ofReal hG hG0, ← ENNReal.ofReal_mul hr] at h
  have H := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hB0),
    ENNReal.toReal_ofReal (mul_nonneg hr (integral_nonneg_of_ae hG0))] using H

private theorem physical_product_lintegral_window_eq_closed
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (H : ℝ≥0) (f : ℝ≥0 × Ω → ℝ≥0∞) (hf : Measurable f) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    (∫⁻ p, f p ∂μ.prod P) = ∫⁻ t in Icc (0 : ℝ) (H : ℝ),
      ∫⁻ ω, f (Real.toNNReal t,ω) ∂P ∂volume := by
  dsimp only
  rw [lintegral_prod _ hf.aemeasurable, lintegral_map
    (Measurable.lintegral_prod_right' hf) measurable_real_toNNReal]
  congr 1
  apply Measure.restrict_congr_set
  have hNull : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    exact ae_iff.2 (by simp)
  filter_upwards [hNull] with t ht
  apply propext
  change (0<t ∧ t≤(H:ℝ)) ↔ (0≤t ∧ t≤(H:ℝ))
  exact and_congr_left (fun _ => ⟨le_of_lt,fun h => lt_of_le_of_ne h (Ne.symm ht)⟩)

theorem ofReal_closed_arrival_sum_eq_tsum
    {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (ω : Ω)
    (hmono : StrictMono (fun n => T n ω)) (htop : Tendsto (fun n => T n ω) atTop atTop)
    (θ : ℝ≥0) (F : ℕ → ℝ) (hF : ∀ i, T i ω ≤ θ → 0 ≤ F i) :
    ENNReal.ofReal (∑ i ∈ Finset.range (count T θ ω), F i) =
      ∑' i, if T i ω ≤ θ then ENNReal.ofReal (F i) else 0 := by
  have hc := (count_path_geometry T ω hmono htop).1
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => hF i ((hc _ _).2 (Finset.mem_range.1 hi)))]
  rw [tsum_eq_sum (s := Finset.range (count T θ ω))]
  · exact Finset.sum_congr rfl fun i hi => (if_pos ((hc _ _).2 (Finset.mem_range.1 hi))).symm
  · intro i hi
    exact if_neg fun h => hi (Finset.mem_range.2 ((hc _ _).1 h))

theorem predictable_physical_product_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (hW : IsStronglyPredictable F W) :
    Measurable (Function.uncurry W) := by
  apply hW.measurable.mono _ le_rfl
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    exact (measurableSet_singleton _).prod (F.le _ _ hA)
  · intro s A hA
    exact measurableSet_Ioi.prod (F.le s _ hA)

private theorem predictableClosedStopGateLocal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0∞)
    (hτ : IsStoppingTime F τ) :
    IsStronglyPredictable F (fun (t : ℝ≥0) ω => if (t : ℝ≥0∞) ≤ τ ω then (1 : ℝ) else 0) := by
  let v := fun (t : ℝ≥0) ω => if (t : ℝ≥0∞) ≤ τ ω then (1 : ℝ) else 0
  have ha : Adapted F v := by
    intro t
    exact Measurable.ite (hτ.measurableSet_ge t) measurable_const measurable_const
  refine avram_wave3_04_strongAdapted_leftContinuous_predictable ha.stronglyAdapted ?_
  intro ω t
  by_cases ht : (t : ℝ≥0∞) ≤ τ ω
  · have he : (fun s => v s ω) =ᶠ[𝓝[Iic t] t] (fun _ => v t ω) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [v, if_pos ht, if_pos ((ENNReal.coe_le_coe.2 hs).trans ht)]
    exact (tendsto_congr' he).2 tendsto_const_nhds
  · have hlt : τ ω < (t : ℝ≥0∞) := lt_of_not_ge ht
    have he : (fun s => v s ω) =ᶠ[𝓝[Iic t] t] (fun _ => v t ω) := by
      have hb : ∀ᶠ s : ℝ≥0 in 𝓝 t, τ ω < (s : ℝ≥0∞) :=
        ENNReal.continuous_coe.continuousAt.eventually (Ioi_mem_nhds hlt)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hb] with s hs
      simp [v,ht,not_le_of_gt hs]
    exact (tendsto_congr' he).2 tendsto_const_nhds


end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r q : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (H : ℝ≥0) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime 𝓕 τ)
    (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (hθEq : ∀ ω, (θ ω : ℝ≥0∞) = min (H : ℝ≥0∞) (τ ω))
    (Z V : ℝ≥0 → Ω → ℝ) (hZ : IsStronglyPredictable 𝓕 Z)
    (hV : IsStronglyPredictable 𝓕 V)
    (A F : ℕ → Ω → ℝ) (hEq : ∀ᵐ ω ∂P, ∀ n,
      Z (T n ω) ω = F n ω ∧ V (T n ω) ω = A n ω ∧
        0 ≤ A n ω ∧ A n ω ≤ max 0 (F n ω))
    (f : ℝ → ℝ) (hf : Measurable f) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    let B := fun ω => ∑ n ∈ Finset.range (count T (θ ω) ω),
      max 0 (Real.exp (-q*(T n ω : ℝ))*(A n ω+f (F n ω-A n ω)-f (F n ω)))
    let K := fun p : ℝ≥0×Ω =>
      let z := Z p.1 p.2
      let l := min (max 0 (V p.1 p.2)) (max 0 z)
      if p.1 ≤ θ p.2 then max 0 (Real.exp (-q*(p.1 : ℝ))*(l+f (z-l)-f z)) else 0
    Integrable B P → Integrable K (μ.prod P) →
      (∫ ω, B ω ∂P) = r*(∫ p, K p ∂(μ.prod P)) := by
  dsimp only
  intro hBI hKI
  letI : IsProbabilityMeasure P := L.isProbability
  let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
  let C := fun n ω => Real.exp (-q*(T n ω : ℝ))*(A n ω+f (F n ω-A n ω)-f (F n ω))
  let B := fun ω => ∑ n ∈ Finset.range (count T (θ ω) ω), max 0 (C n ω)
  let l := fun p : ℝ≥0×Ω => min (max 0 (V p.1 p.2)) (max 0 (Z p.1 p.2))
  let Q := fun p : ℝ≥0×Ω => Real.exp (-q*(p.1 : ℝ))*(l p+f (Z p.1 p.2-l p)-f (Z p.1 p.2))
  let K := fun p : ℝ≥0×Ω => if p.1 ≤ θ p.2 then max 0 (Q p) else 0
  change (∫ ω, B ω ∂P) = r*(∫ p, K p ∂(μ.prod P))
  have hK : Measurable K := by
    have hz := predictable_physical_product_measurable 𝓕 Z hZ
    have hv := predictable_physical_product_measurable 𝓕 V hV
    have hl : Measurable l := (measurable_const.max hv).min (measurable_const.max hz)
    have hQ : Measurable Q := (measurable_const.mul
      (measurable_coe_nnreal_real.comp measurable_fst)).exp.mul
      ((hl.add (hf.comp (hz.sub hl))).sub (hf.comp hz))
    exact (measurable_const.max hQ).ite
      (measurableSet_le measurable_fst (hθ.comp measurable_snd)) measurable_const
  have hB0 (ω : Ω) : 0 ≤ B ω := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hK0 (p : ℝ≥0×Ω) : 0 ≤ K p := by
    dsimp [K]
    split <;> simp only [le_max_left,le_refl]
  apply real_compensation_of_lintegral_compensation P (μ.prod P) B K r hT.1.le hBI hKI
    (ae_of_all _ hB0) (ae_of_all _ hK0)
  let gate := fun (t : ℝ≥0) (ω : Ω) => if (t : ℝ≥0∞) ≤ τ ω then (1 : ℝ) else 0
  let g := fun p : ℝ≥0×Ω => ENNReal.ofReal (gate p.1 p.2 * Q p)
  have hg : Measurable[𝓕.predictable] g := by
    have hgτ := (predictableClosedStopGateLocal 𝓕 τ hτ).measurable
    have ht : Measurable[𝓕.predictable] (@Prod.fst ℝ≥0 Ω) := by
      apply measurable_of_Ioi
      intro s
      have he : (@Prod.fst ℝ≥0 Ω) ⁻¹' Ioi s = Ioi s ×ˢ (univ : Set Ω) := by ext; simp
      rw [he]
      exact measurableSet_predictable_Ioi_prod MeasurableSet.univ
    have hl : Measurable[𝓕.predictable] l :=
      (measurable_const.max hV.measurable).min (measurable_const.max hZ.measurable)
    have hQ : Measurable[𝓕.predictable] Q :=
      ((measurable_const.mul (measurable_coe_nnreal_real.comp ht)).exp).mul
        ((hl.add (hf.comp (hZ.measurable.sub hl))).sub (hf.comp hZ.measurable))
    exact ENNReal.measurable_ofReal.comp (hgτ.mul hQ)
  have hc := observation_clock_predictable_compensation L r T hT H g hg
  have he (ω : Ω) (n : ℕ) : T n ω ≤ θ ω ↔ T n ω ≤ H ∧ (T n ω : ℝ≥0∞) ≤ τ ω := by
    rw [← ENNReal.coe_le_coe, hθEq, le_min_iff, ENNReal.coe_le_coe]
  have hLeft : (∫⁻ ω, ENNReal.ofReal (B ω) ∂P) =
      ∫⁻ ω, ∑' n, if T n ω ≤ H then g (T n ω,ω) else 0 ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hEq] with ω hω
    have h := ofReal_closed_arrival_sum_eq_tsum T ω (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2
      (θ ω) (fun n => max 0 (C n ω)) (fun _ _ => le_max_left _ _)
    change ENNReal.ofReal (B ω) = _ at h ⊢
    rw [h]
    apply tsum_congr
    intro n
    obtain ⟨hz,hv,ha0,hab⟩ := hω n
    by_cases h1 : T n ω ≤ H <;> by_cases h2 : (T n ω : ℝ≥0∞) ≤ τ ω <;>
      simp [he, h1,h2,g,gate,Q,l,C,hz,hv,max_eq_right ha0,min_eq_left hab,ENNReal.ofReal_max]
  have hRight : (∫⁻ p, ENNReal.ofReal (K p) ∂(μ.prod P)) =
      ∫⁻ t in Icc (0 : ℝ) (H : ℝ), ∫⁻ ω, g (Real.toNNReal t,ω) ∂P ∂volume := by
    have hw := physical_product_lintegral_window_eq_closed P H
      (fun p => ENNReal.ofReal (K p)) (ENNReal.measurable_ofReal.comp hK)
    change (∫⁻ p, ENNReal.ofReal (K p) ∂(μ.prod P)) =
      ∫⁻ t in Icc (0 : ℝ) (H : ℝ), ∫⁻ ω, ENNReal.ofReal (K (Real.toNNReal t,ω)) ∂P ∂volume at hw
    rw [hw]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc : MeasurableSet (Icc 0 (H : ℝ)))] with t ht
    apply lintegral_congr
    intro ω
    have hH : Real.toNNReal t ≤ H := NNReal.coe_le_coe.1 (by
      rw [Real.coe_toNNReal _ ht.1]
      exact ht.2)
    have hx : Real.toNNReal t ≤ θ ω ↔ (Real.toNNReal t : ℝ≥0∞) ≤ τ ω := by
      rw [← ENNReal.coe_le_coe,hθEq,le_min_iff,ENNReal.coe_le_coe]
      exact ⟨And.right,fun h => ⟨hH,h⟩⟩
    by_cases h : (Real.toNNReal t : ℝ≥0∞) ≤ τ ω <;>
      simp [K,g,gate,h,hx,ENNReal.ofReal_max]
  rw [hLeft,hRight]
  exact hc
