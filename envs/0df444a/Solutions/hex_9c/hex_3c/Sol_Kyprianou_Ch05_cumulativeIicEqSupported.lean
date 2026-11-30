-- Prove2me | solution 1 for Kyprianou.Ch05.cumulativeIicEqSupported
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:29:22.233181+00:00
-- url     : https://prove2.me/submissions/11e93b27-3ea4-4640-9caa-faf717101a19

import Mathlib
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Negative points have zero mass, so the two cumulative functions coincide. -/
theorem solution (U : Measure Real) (hs : U (Iio 0) = 0) (x : Real) :
    U (Iic x) = U (Icc 0 x) := by
  apply le_antisymm
  · have hsub : Iic x ⊆ Icc 0 x ∪ Iio 0 := by
      intro z hz
      by_cases h : 0 ≤ z
      · exact Or.inl ⟨h,hz⟩
      · exact Or.inr (lt_of_not_ge h)
    calc
      U (Iic x) ≤ U (Icc 0 x ∪ Iio 0) := measure_mono hsub
      _ ≤ U (Icc 0 x) + U (Iio 0) := measure_union_le _ _
      _ = U (Icc 0 x) := by rw [hs,add_zero]
  · exact measure_mono Icc_subset_Iic_self
