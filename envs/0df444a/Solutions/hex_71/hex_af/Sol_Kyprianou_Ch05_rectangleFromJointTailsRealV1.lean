-- Prove2me | solution 1 for Kyprianou.Ch05.rectangleFromJointTailsRealV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:28:03.979089+00:00
-- url     : https://prove2.me/submissions/d32ced81-8df5-4418-8e0e-14816a5ea783

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Ring
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
/-- Recover a finite rectangle's mass by two nested tail differences. -/
theorem solution
    (M : Measure (Real × Real)) [IsFiniteMeasure M]
    (a A b B : Real) (ha : a < A) (hb : b < B) :
    (M (Ioc a A ×ˢ Ioc b B)).toReal =
      (M (Ioi a ×ˢ Ioi b)).toReal - (M (Ioi A ×ˢ Ioi b)).toReal -
      (M (Ioi a ×ˢ Ioi B)).toReal + (M (Ioi A ×ˢ Ioi B)).toReal := by
  have hDiff (S T : Set (Real × Real)) (hs : T ⊆ S) (ht : MeasurableSet T) :
      (M (S \ T)).toReal = (M S).toReal - (M T).toReal := by
    rw [measure_sdiff hs ht.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hs) (measure_ne_top _ _)]
  have hrow (t : Real) :
      (M (Ioc a A ×ˢ Ioi t)).toReal =
        (M (Ioi a ×ˢ Ioi t)).toReal - (M (Ioi A ×ˢ Ioi t)).toReal := by
    have he : (Ioi a ×ˢ Ioi t) \ (Ioi A ×ˢ Ioi t) = Ioc a A ×ˢ Ioi t := by
      ext z
      simp only [mem_sdiff, mem_prod, mem_Ioi, mem_Ioc, not_and]
      constructor
      · intro h
        exact ⟨⟨h.1.1, le_of_not_gt (fun hA => h.2 hA h.1.2)⟩, h.1.2⟩
      · intro h
        exact ⟨⟨h.1.1,h.2⟩,fun hA _ => (not_lt_of_ge h.1.2) hA⟩
    rw [← he]
    exact hDiff _ _ (prod_mono (Ioi_subset_Ioi ha.le) Subset.rfl)
      (measurableSet_Ioi.prod measurableSet_Ioi)
  have he : (Ioc a A ×ˢ Ioi b) \ (Ioc a A ×ˢ Ioi B) = Ioc a A ×ˢ Ioc b B := by
    ext z
    simp only [mem_sdiff, mem_prod, mem_Ioi, mem_Ioc, not_and]
    constructor
    · intro h
      exact ⟨h.1.1, h.1.2, le_of_not_gt (fun hB => h.2 h.1.1 hB)⟩
    · intro h
      exact ⟨⟨h.1,h.2.1⟩,fun _ hB => (not_lt_of_ge h.2.2) hB⟩
  rw [← he, hDiff _ _ (prod_mono Subset.rfl (Ioi_subset_Ioi hb.le))
    (measurableSet_Ioc.prod measurableSet_Ioi), hrow b, hrow B]
  ring
