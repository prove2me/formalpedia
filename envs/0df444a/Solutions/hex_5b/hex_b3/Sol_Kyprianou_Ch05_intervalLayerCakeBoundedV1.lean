-- Prove2me | solution 1 for Kyprianou.Ch05.intervalLayerCakeBoundedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:58:36.497741+00:00
-- url     : https://prove2.me/submissions/9bad2fd5-3d8b-4698-be5a-c08a758be0f2

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Layer cake restricted to the bounded range of an increasing test. -/
theorem solution (N : Measure Real) (a b : Real) (hab : a < b)
    (g : Real → Real) (hg : Measurable g)
    (hm : MonotoneOn g (Icc a b)) (hn : 0 ≤ g a)
    (hfin : N (Ioc a b) < ⊤) :
    (∫ z in Ioc a b, g z ∂N) =
      ∫ t in Ioc 0 (g b), ((N.restrict (Ioc a b)) {z | t < g z}).toReal := by
  letI : IsFiniteMeasure (N.restrict (Ioc a b)) := ⟨by simpa using hfin⟩
  have hb (z : Real) (hz : z ∈ Ioc a b) : 0 ≤ g z ∧ g z ≤ g b :=
    ⟨hn.trans (hm ⟨le_rfl,hab.le⟩ ⟨hz.1.le,hz.2⟩ hz.1.le),
      hm ⟨hz.1.le,hz.2⟩ ⟨hab.le,le_rfl⟩ hz.2⟩
  have hnn : 0 ≤ᵐ[N.restrict (Ioc a b)] g := by
    filter_upwards [ae_restrict_mem (μ := N) measurableSet_Ioc] with z hz
    exact (hb z hz).1
  have hi : Integrable g (N.restrict (Ioc a b)) := by
    apply Integrable.of_bound hg.aestronglyMeasurable (g b)
    filter_upwards [ae_restrict_mem (μ := N) measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (hb z hz).1]
    exact (hb z hz).2
  rw [hi.integral_eq_integral_meas_lt hnn]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro t ht
  have ht' : g b < t := by
    by_contra! h
    exact ht.2 ⟨ht.1,h⟩
  change ((N.restrict (Ioc a b)) {z | t < g z}).toReal = 0
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hg)]
  have he : {z : Real | t < g z} ∩ Ioc a b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (not_lt_of_ge ((hb z hz.2).2.trans ht'.le)) hz.1
  rw [he,measure_empty,ENNReal.toReal_zero]
