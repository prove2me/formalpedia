-- Prove2me | solution 1 for EthierKurtz.SMI.condExp_comp_comap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:26:14.553479+00:00
-- url     : https://prove2.me/submissions/c2abcb15-0d57-4b84-a26a-9da869fc3927

import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

theorem solution {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → Ω') (hf : Measurable f)
    (μ : Measure Ω') (hμ : P.map f = μ)
    (m' : MeasurableSpace Ω') (hm' : m' ≤ mΩ') (g : Ω' → ℝ) (hg : Integrable g μ) :
    P[g ∘ f | m'.comap f] =ᵐ[P] μ[g | m'] ∘ f := by
  let : MeasurableSpace Ω' := mΩ'
  subst hμ
  have hcomap : m'.comap f ≤ mΩ := (MeasurableSpace.comap_mono hm').trans hf.comap_le
  have hgf : Integrable (g ∘ f) P := hg.comp_measurable hf
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hcomap hgf ?_ ?_ ?_
  · intro s _ _
    exact (integrable_condExp.comp_measurable hf).integrableOn
  · intro s hs _
    obtain ⟨t, ht, rfl⟩ := hs
    have htm : MeasurableSet t := hm' t ht
    simp only [Function.comp_apply]
    rw [← setIntegral_map htm (stronglyMeasurable_condExp.mono hm').aestronglyMeasurable
        hf.aemeasurable,
      ← setIntegral_map htm hg.aestronglyMeasurable hf.aemeasurable]
    exact setIntegral_condExp hm' hg ht
  · exact (stronglyMeasurable_condExp.comp_measurable
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
