-- Prove2me | solution 1 for Mata2024.Bridges.finiteMassOrderedWidthGapEventually
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:50:49.436654+00:00
-- url     : https://prove2.me/submissions/1273a74d-f86c-442c-8f52-975a1dac7101

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (m : A→ℝ) (d l u : ℝ→A→ℝ)
    (hm : Measurable m) (hm0 : ∀ a, m a ∈ Icc (0:ℝ) 1)
    (hd : ∀ ε > 0, Measurable (d ε))
    (hl : ∀ ε > 0, Measurable (l ε))
    (hu : ∀ ε > 0, Measurable (u ε))
    (hB : ∀ᶠ ε : ℝ in 𝓝[>]0, ∀ᵐ a ∂μ, 0≤l ε a ∧ u ε a≤1 ∧
        l ε a ≤ m a ∧ m a≤u ε a ∧ l ε a≤d ε a ∧ d ε a≤u ε a)
    (h : Tendsto (fun ε : ℝ => ∫ a,u ε a-l ε a ∂μ) (𝓝[>]0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ a,|d ε a-m a| ∂μ) (𝓝[>]0) (𝓝 0) := by
  have hp : ∀ᶠ ε : ℝ in 𝓝[>]0, 0<ε := self_mem_nhdsWithin
  have hI (ε : ℝ) (he : 0<ε) (hh : ∀ᵐ a ∂μ,
      0≤l ε a ∧ u ε a≤1 ∧ l ε a ≤ m a ∧ m a≤u ε a ∧ l ε a≤d ε a ∧ d ε a≤u ε a) :
      Integrable (fun a => |d ε a-m a|) μ ∧ Integrable (fun a => u ε a-l ε a) μ := by
    refine ⟨Integrable.of_bound ((hd ε he).sub hm).abs.aestronglyMeasurable 1 ?_,
      Integrable.of_bound ((hu ε he).sub (hl ε he)).aestronglyMeasurable 1 ?_⟩
    · filter_upwards [hh] with a ha
      rw [Real.norm_eq_abs,abs_abs,abs_le]
      exact ⟨by linarith [ha.1,ha.2.2.2.2.1,(hm0 a).2],by
        linarith [ha.2.1,ha.2.2.2.2.2,(hm0 a).1]⟩
    · filter_upwards [hh] with a ha
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1]
  have hUpper : ∀ᶠ ε : ℝ in 𝓝[>]0, (∫ a,|d ε a-m a| ∂μ) ≤ ∫ a,u ε a-l ε a ∂μ := by
    filter_upwards [hp,hB] with ε he hh
    apply integral_mono_ae (hI ε he hh).1 (hI ε he hh).2
    filter_upwards [hh] with a ha
    rw [abs_le]
    constructor <;> linarith [ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2.1,ha.2.2.2.2.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))) hUpper
