-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_generator_band_product_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:49:44.260785+00:00
-- url     : https://prove2.me/submissions/e245b744-e8fa-4c9b-91a5-27a3bd1e0403

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [SFinite μ] (v E : ℝ → ℝ)
    (hv : Measurable v) (hE : IntegrableOn E (Iio (0 : ℝ)) μ)
    (x e : ℝ)
    (hJ : ∀ t ∈ Icc (x+e) (x+2*e), ∀ y < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand v t y‖ ≤ E y) :
    Integrable (fun p : ℝ × ℝ =>
      SpectrallyNegativeLevy.generatorIntegrand v (x+p.1) p.2)
      ((volume.restrict (Ioc e (2*e))).prod (μ.restrict (Iio (0 : ℝ)))) := by
  let m := (volume : Measure ℝ).restrict (Ioc e (2*e))
  let n := μ.restrict (Iio (0 : ℝ))
  have hs : Measurable (fun p : ℝ × ℝ => x+p.1) := measurable_const.add measurable_fst
  have hvd : Measurable (deriv v) := measurable_deriv v
  have hM : Measurable (fun p : ℝ × ℝ =>
      SpectrallyNegativeLevy.generatorIntegrand v (x+p.1) p.2) := by
    unfold SpectrallyNegativeLevy.generatorIntegrand
    exact ((hv.comp (hs.add measurable_snd)).sub (hv.comp hs)).sub
      (((hvd.comp hs).mul measurable_snd).mul
        ((measurable_const.indicator measurableSet_Ioo).comp measurable_snd))
  have ht : ∀ᵐ p ∂(m.prod n), p.1 ∈ Ioc e (2*e) :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem (μ := volume) measurableSet_Ioc))
  have hy : ∀ᵐ p ∂(m.prod n), p.2 ∈ Iio (0 : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae ((ae_restrict_mem (μ := μ) measurableSet_Iio))
  refine (hE.comp_snd m).mono' hM.aestronglyMeasurable ?_
  filter_upwards [ht,hy] with p hp hpy
  exact hJ (x+p.1) ⟨by linarith [hp.1],by linarith [hp.2]⟩ p.2 hpy
