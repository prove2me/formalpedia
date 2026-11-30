-- Prove2me | solution 1 for Kyprianou.Ch05.karamataMonotoneDensityInfinityV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:07.33903+00:00
-- url     : https://prove2.me/submissions/3b9cfefa-8320-418a-89eb-8edd9d2f2fee

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_2f.hex_cd.Thm_Kyprianou_Ch05_karamataTauberianInfinity
import Theorems.hex_e1.hex_95.Thm_Kyprianou_Ch05_monotoneDensityInfinityForward
import Theorems.hex_90.hex_88.Thm_Kyprianou_Ch05_monotoneDensityInfinityReverse
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05 Set


/-- Theorem 5.14, p. 127: both directions of the monotone-density theorem. -/
theorem solution
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L)
    (hRho : 0 < rho)
    (hDensity : U =
      ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
        (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hMeasurable : Measurable u)
    (hLocallyFinite : ∀ a : Real, U (Set.Icc 0 a) < ⊤)
    (hEventuallyMonotone : UltimatelyMonotone u) :
    (Tendsto
       (fun theta : Real =>
         (positiveLaplace U theta).toReal /
           (theta ^ (-rho) * L (1 / theta)))
       (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1)) ↔
    (Tendsto
       (fun x : Real =>
         u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
       atTop (nhds 1))
 := by
  have hs : U (Iio 0) = 0 := by
    rw [hDensity, withDensity_apply _ measurableSet_Iio]
    rw [Measure.restrict_restrict measurableSet_Iio]
    have he : Iio (0 : Real) ∩ Ici 0 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ici, mem_empty_iff_false]
      exact ⟨fun h => (not_lt_of_ge h.2 h.1).elim, False.elim⟩
    rw [he, Measure.restrict_empty, lintegral_zero_measure]
  have h := karamataTauberianInfinity U L rho hL hRho.le hs
  exact h.trans ⟨monotoneDensityInfinityForward U u L rho hL hRho hDensity
    hNonnegative hMeasurable hLocallyFinite hEventuallyMonotone,
    monotoneDensityInfinityReverse U u L rho hL hRho hDensity
      hNonnegative hMeasurable hLocallyFinite hEventuallyMonotone⟩
