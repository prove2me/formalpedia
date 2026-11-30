-- Prove2me | solution 1 for Kyprianou.Ch06.stableUnitTimePositivity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:58:48.711258+00:00
-- url     : https://prove2.me/submissions/04338135-f00e-40a6-a0b2-94f2dd519dda

import Theorems.hex_eb.hex_25.Thm_Kyprianou_Ch06_stablePositiveLaplaceCharacteristic
import Theorems.hex_c5.hex_6e.Thm_Kyprianou_Ch06_stableCharacteristicNonnegativeProbability
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha))) :
    P {omega | 0 ≤ X 1 omega} = ENNReal.ofReal (1 / alpha) := by
  let _ : IsProbabilityMeasure (P.map (X 1)) := Measure.isProbabilityMeasure_map (hX.1 1).aemeasurable
  have hc := stablePositiveLaplaceCharacteristic P X alpha hAlpha hX hStable
  have hh := stableCharacteristicNonnegativeProbability (P.map (X 1)) alpha hAlpha hc
  rw [Measure.map_apply (hX.1 1) measurableSet_Ici] at hh
  exact hh
