-- Prove2me | solution 1 for Kyprianou.Ch05.densityCumulativeIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:48:50.364539+00:00
-- url     : https://prove2.me/submissions/62167d48-221a-4611-9509-35d3192e12f5

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

/-- The cumulative mass of a nonnegative measurable density is its integral over the positive interval. -/
theorem solution (U : Measure Real) (u : Real → Real)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x : Real => ENNReal.ofReal (u x)))
    (hn : ∀ x : Real, 0 ≤ x → 0 ≤ u x) (hm : Measurable u) (x : Real) :
    (cumulativePotential U x).toReal = ∫ t in Ioc 0 x, u t := by
  unfold cumulativePotential
  rw [hDensity,withDensity_apply _ measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have hs : Icc (0:Real) x ∩ Ici 0 = Icc 0 x := inter_eq_left.mpr (fun _ hz => hz.1)
  rw [hs,← restrict_Ioc_eq_restrict_Icc]
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hn t ht.1.le
  · exact hm.aestronglyMeasurable
