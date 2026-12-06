-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceSupremumNoPlateauFromClockLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:25:15.441827+00:00
-- url     : https://prove2.me/submissions/62868c66-6615-4c3f-86b2-f7801f113299

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- An atomless supremum at an independent exponential observation time
rules out all time intervals of constancy at any fixed level, simultaneously
over the endpoints, almost surely. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ℝ≥0 → Ω → ℝ) (q φ x : ℝ) (hq : 0 < q)
    (hM : AEMeasurable (fun p : Ω × ℝ => R p.2.toNNReal p.1) (P.prod (expMeasure q)))
    (hLaw : (P.prod (expMeasure q)).map (fun p : Ω × ℝ => R p.2.toNNReal p.1) = expMeasure φ) :
    ∀ᵐ w ∂P, ∀ a b : ℝ≥0, a < b → ∃ r ∈ Ioo a b, R r w ≠ x := by
  haveI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  have hInterval (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : 0 < expMeasure q (Ioo a b) := by
    change 0 < (volume.withDensity (exponentialPDF q)) (Ioo a b)
    have hPdf : Measurable (exponentialPDF q) := (measurable_exponentialPDFReal q).ennreal_ofReal
    rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_pos_iff hPdf]
    have hh : Ioo a b ⊆ Function.support (exponentialPDF q) ∩ Ioo a b := by
      intro r hr
      exact ⟨(ENNReal.ofReal_pos.mpr (exponentialPDFReal_pos hq (ha.trans_lt hr.1))).ne', hr⟩
    exact (show 0 < volume (Ioo a b) by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le (measure_mono hh)
  have hSingle : expMeasure φ ({x} : Set ℝ) = 0 := by
    change (volume.withDensity (exponentialPDF φ)) ({x} : Set ℝ) = 0
    exact measure_singleton x
  have hAtom : P.prod (expMeasure q) ((fun p : Ω × ℝ => R p.2.toNNReal p.1) ⁻¹' {x}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hM (measurableSet_singleton x), hLaw, hSingle]
  have hNo : ∀ᵐ p : Ω × ℝ ∂P.prod (expMeasure q), R p.2.toNNReal p.1 ≠ x := by
    simpa only [ae_iff, not_not, Set.preimage, Set.mem_singleton_iff] using hAtom
  filter_upwards [Measure.ae_ae_of_ae_prod hNo] with w hw a b hab
  by_contra! hn
  have hNull : (expMeasure q) {r | R r.toNNReal w = x} = 0 := by
    simpa only [not_not] using ae_iff.mp hw
  have hSub : Ioo (a : ℝ) (b : ℝ) ⊆ {r | R r.toNNReal w = x} := by
    intro r hr
    have hr0 : 0 ≤ r := a.coe_nonneg.trans hr.1.le
    have he := Real.coe_toNNReal r hr0
    exact hn r.toNNReal ⟨NNReal.coe_lt_coe.mp (he.symm ▸ hr.1), NNReal.coe_lt_coe.mp (he.symm ▸ hr.2)⟩
  exact (hInterval a b a.coe_nonneg (NNReal.coe_lt_coe.mpr hab)).ne'
    (measure_mono_null hSub hNull)
