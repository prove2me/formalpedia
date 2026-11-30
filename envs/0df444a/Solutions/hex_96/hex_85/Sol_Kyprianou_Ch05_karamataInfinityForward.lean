-- Prove2me | solution 1 for Kyprianou.Ch05.karamataInfinityForward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:25:09.100143+00:00
-- url     : https://prove2.me/submissions/e9a01d24-1320-4b56-b925-0d7339c757e8

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_f3.hex_97.Thm_Kyprianou_Ch05_karamataForwardFilter
import Theorems.hex_40.hex_ab.Thm_Kyprianou_Ch05_karamataInfinityAllFinite
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
theorem solution
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L) (hRho : 0 ≤ rho)
    (hSupport : U (Iio 0) = 0) :
    Tendsto (fun theta : Real => (positiveLaplace U theta).toReal / (theta ^ (-rho) * L (1 / theta))) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) →
    Tendsto (fun x : Real => (cumulativePotential U x).toReal / (x ^ rho * L x / Real.Gamma (1 + rho))) atTop (nhds 1) := by
  intro h
  apply karamataForwardFilter U L rho atTop _ hRho hSupport
    (karamataInfinityAllFinite U L rho hSupport h) (eventually_gt_atTop 0) hL.1
  · intro t ht
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · exact tendsto_id.const_div_atTop t
    · filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      exact div_pos ht hx
  · intro t ht
    simpa using hL.2 t ht
  · exact h
