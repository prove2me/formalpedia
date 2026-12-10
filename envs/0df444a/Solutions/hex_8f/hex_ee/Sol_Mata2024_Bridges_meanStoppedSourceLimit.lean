-- Prove2me | solution 1 for Mata2024.Bridges.meanStoppedSourceLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:15:54.880216+00:00
-- url     : https://prove2.me/submissions/97d2fede-844c-422b-a333-ba3f40afbb09

import Theorems.hex_4a.hex_6b.Thm_Mata2024_Bridges_rightContinuousIntegralAverage
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω→ℝ≥0∞) (hT : Measurable T) (hTp : ∀ᵐ ω ∂P, 0<T ω)
    (K : Ω×ℝ→ℝ) (hmK : Measurable K) (C z : ℝ) (hC : 0 ≤ C)
    (hB : ∀ (ω : Ω) (t : ℝ), 0 ≤ t → ‖K (ω,t)‖ ≤ C)
    (hK : ∀ᵐ ω ∂P, ContinuousWithinAt (fun t => K (ω,t)) (Ici 0) 0 ∧ K (ω,0)=z) :
    let Q (t : ℝ) := ∫ ω, (∫ s in (0:ℝ)..t,
      if (s.toNNReal : ℝ≥0∞)<T ω then K (ω,s) else 0) ∂P
    Tendsto (fun t => Q t/t) (𝓝[>]0) (𝓝 z) := by
  dsimp only
  let J (ω : Ω) (s : ℝ) := if (s.toNNReal : ℝ≥0∞)<T ω then K (ω,s) else 0
  let F (t : ℝ) (ω : Ω) := (∫ s in (0:ℝ)..t,J ω s)/t
  have hmJ : Measurable (fun p : Ω×ℝ => J p.1 p.2) :=
    Measurable.ite (measurableSet_lt
      (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
      (hT.comp measurable_fst)) hmK measurable_const
  have hmF (t : ℝ) (ht : 0≤t) : Measurable (F t) := by
    have H := (hmJ.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 t))).measurable
    simpa only [F,intervalIntegral.integral_of_le ht] using H.div_const t
  have hBound (t : ℝ) (ht : 0<t) (ω : Ω) : ‖F t ω‖≤C := by
    have h (s : ℝ) (hs : s ∈ uIoc (0:ℝ) t) : ‖J ω s‖≤C := by
      rw [uIoc_of_le ht.le] at hs
      unfold J
      split_ifs
      · exact hB ω s hs.1.le
      · simpa only [norm_zero] using hC
    have H := intervalIntegral.norm_integral_le_of_norm_le_const h
    rw [show F t ω = (∫ s in (0:ℝ)..t,J ω s)/t from rfl,norm_div,Real.norm_eq_abs t,
      abs_of_pos ht,div_le_iff₀ ht]
    simpa only [sub_zero,abs_of_pos ht] using H
  have hp : ∀ᵐ ω ∂P, Tendsto (fun t => F t ω) (𝓝[>]0) (𝓝 z) := by
    filter_upwards [hTp,hK] with ω ho hK₀
    have hm : Measurable (J ω) := hmJ.comp (measurable_const.prodMk measurable_id)
    have hO : Continuous (fun t : ℝ => (t.toNNReal : ℝ≥0∞)) :=
      ENNReal.continuous_coe.comp continuous_real_toNNReal
    have hE : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (t.toNNReal : ℝ≥0∞)<T ω := by
      have H : ∀ᶠ u in 𝓝 ((0:ℝ).toNNReal : ℝ≥0∞), u<T ω := by
        simpa only [Real.toNNReal_zero,ENNReal.coe_zero] using
          (show ∀ᶠ u in 𝓝 (0:ℝ≥0∞), u<T ω from Iio_mem_nhds ho)
      exact hO.continuousAt.eventually H
    have hb : J ω 0=z := by
      simpa only [J,Real.toNNReal_zero,ENNReal.coe_zero,if_pos ho] using hK₀.2
    have hc : ContinuousWithinAt (J ω) (Ici 0) 0 := by
      refine hK₀.1.congr_of_eventuallyEq_of_mem ?_ (show (0:ℝ)∈Ici 0 from mem_Ici.mpr le_rfl)
      filter_upwards [nhdsWithin_le_nhds hE] with t ht
      exact if_pos ht
    simpa only [F,hb] using Mata2024.Bridges.rightContinuousIntegralAverage (J ω) hm hc
  have hpos : ∀ᶠ t : ℝ in 𝓝[>]0, 0<t := self_mem_nhdsWithin
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => C)
    (hpos.mono
      (fun t ht => (hmF t ht.le).aestronglyMeasurable))
    (hpos.mono
      (fun t ht => ae_of_all _ (hBound t ht))) (integrable_const C) hp
  simp only [integral_const,probReal_univ,one_smul] at h
  convert h using 1
  funext t
  simp only [F,J,integral_div]
