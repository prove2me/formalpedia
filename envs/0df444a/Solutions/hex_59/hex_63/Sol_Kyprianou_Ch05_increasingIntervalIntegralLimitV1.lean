-- Prove2me | solution 1 for Kyprianou.Ch05.increasingIntervalIntegralLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:00:00.241989+00:00
-- url     : https://prove2.me/submissions/58bae64d-3a70-4a39-adc7-2e0a0e8df68f

import Theorems.hex_5b.hex_b3.Thm_Kyprianou_Ch05_intervalLayerCakeBoundedV1
import Theorems.hex_0f.hex_69.Thm_Kyprianou_Ch05_strictMonoThresholdIntervalV1
import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Interval mass convergence implies convergence of bounded increasing test integrals. -/
theorem solution {I : Type} (l : Filter I) [l.IsCountablyGenerated]
    (M : I → Measure Real) (R : Measure Real) (a b : Real) (hab : a < b)
    (g : Real → Real) (hg : Measurable g) (hc : ContinuousOn g (Icc a b))
    (hm : StrictMonoOn g (Icc a b)) (hn : 0 ≤ g a)
    (hfin : ∀ i, M i (Ioc a b) < ⊤) (hfinR : R (Ioc a b) < ⊤)
    (hlim : ∀ r ∈ Icc a b, Tendsto (fun i => (M i (Ioc r b)).toReal)
      l (nhds (R (Ioc r b)).toReal)) :
    Tendsto (fun i => ∫ z in Ioc a b, g z ∂(M i)) l (nhds (∫ z in Ioc a b, g z ∂(R))) := by
  simp_rw [Kyprianou.Ch05.intervalLayerCakeBoundedV1 _ a b hab g hg hm.monotoneOn hn
    (hfin _), Kyprianou.Ch05.intervalLayerCakeBoundedV1 R a b hab g hg hm.monotoneOn hn hfinR]
  let C := (R (Ioc a b)).toReal+1
  have hC : ∀ᶠ i in l, (M i (Ioc a b)).toReal ≤ C :=
    ((tendsto_order.1 (hlim a ⟨le_rfl,hab.le⟩)).2 C (by dsimp [C]; linarith)).mono
      (fun _ hi => hi.le)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · apply Eventually.of_forall
    intro i
    apply Measurable.aestronglyMeasurable
    apply Measurable.ennreal_toReal
    exact Antitone.measurable fun t s hts => measure_mono fun z hz => hts.trans_lt hz
  · filter_upwards [hC] with i hi
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
      Measure.restrict_apply (measurableSet_lt measurable_const hg)]
    exact (ENNReal.toReal_mono (hfin i).ne (measure_mono inter_subset_right)).trans hi
  · apply integrable_const
  · apply Eventually.of_forall
    intro t
    obtain ⟨r,hr,he⟩ := Kyprianou.Ch05.strictMonoThresholdIntervalV1 g a b t hab hc hm
    simpa only [Measure.restrict_apply (measurableSet_lt measurable_const hg),he] using hlim r hr
