-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.aeIndependentProductMap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:21:35.627911+00:00
-- url     : https://prove2.me/submissions/e856e3b4-9ee4-484d-9b1b-642e4b39913a

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

/-- Mapping two independently sampled quantities through separately a.e.
measurable observations preserves their product law. This permits moving
between a raw horizon sample and its genuine law. -/
theorem solution {Ω E A B : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure Ω) [SFinite μ]
    (ν : Measure E) [SFinite ν] (f : Ω → A) (g : E → B)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    (μ.prod ν).map (fun p => (f p.1, g p.2)) = (μ.map f).prod (ν.map g) := by
  have hF : ∀ᵐ p : Ω × E ∂(μ.prod ν), f p.1 = hf.mk f p.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hf.ae_eq_mk
  have hG : ∀ᵐ p : Ω × E ∂(μ.prod ν), g p.2 = hg.mk g p.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hg.ae_eq_mk
  change (μ.prod ν).map (Prod.map f g) = _
  have hFG : Prod.map f g =ᵐ[μ.prod ν] Prod.map (hf.mk f) (hg.mk g) := by
    filter_upwards [hF,hG] with p hp hq
    exact Prod.ext hp hq
  rw [Measure.map_congr hFG, Measure.map_congr hf.ae_eq_mk,
    Measure.map_congr hg.ae_eq_mk]
  exact (Measure.map_prod_map μ ν hf.measurable_mk hg.measurable_mk).symm
