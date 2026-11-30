-- Prove2me | solution 1 for Kyprianou.Ch05.levyTailDensityMeasurableFiniteLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:53:50.323054+00:00
-- url     : https://prove2.me/submissions/d49b0ca6-195a-4d1d-9b1f-9b094ce8c3a4

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Theorems.hex_ef.hex_7a.Thm_Kyprianou_Ch05_killedTailLaplaceTransform
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false
/-- The tail density is measurable and has finite transforms. -/
theorem solution
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi) :
    Measurable (fun x : Real => (Pi (Ioi x)).toReal) ∧
    ∀ s : Real, 0 < s →
      positiveLaplace
        (((volume : Measure Real).restrict (Ici 0)).withDensity
          (fun x : Real => ENNReal.ofReal ((Pi (Ioi x)).toReal)))
        s ≠ ⊤ := by
  constructor
  · have hanti : Antitone (fun x : Real => Pi (Ioi x)) := by
      intro a b hab
      exact measure_mono (Ioi_subset_Ioi hab)
    exact ENNReal.measurable_toReal.comp hanti.measurable
  · intro s hs
    rw [killedTailLaplaceTransform d Pi Phi hTriplet s hs]
    exact ENNReal.ofReal_ne_top
