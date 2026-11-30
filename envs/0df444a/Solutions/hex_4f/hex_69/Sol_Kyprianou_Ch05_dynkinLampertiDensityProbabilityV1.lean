-- Prove2me | solution 1 for Kyprianou.Ch05.dynkinLampertiDensityProbabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:53:22.075426+00:00
-- url     : https://prove2.me/submissions/d5f454c9-0139-4e2d-b72e-413e08e6f7eb

import Theorems.hex_99.hex_3e.Thm_Kyprianou_Ch05_stablePassageDensityMassV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- The Dynkin-Lamperti density defines a probability measure. -/
theorem solution (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1) :
    IsProbabilityMeasure (((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm : Measurable (fun p : Real × Real =>
      ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2)) := by
    unfold dynkinLampertiDensity
    fun_prop
  rw [lintegral_prod _ hm.aemeasurable]
  simpa only [dynkinLampertiDensity,show -alpha-1 = -1-alpha by ring] using
    stablePassageDensityMassV1 alpha 1 ha hb zero_lt_one
