-- Prove2me | solution 1 for Kyprianou.Ch05.canonicalPositivePoissonNoFixedJumpV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:27:03.526048+00:00
-- url     : https://prove2.me/submissions/ca3c3c76-367f-4787-ba7d-3d59687c89e3

import Theorems.hex_5d.hex_78.Thm_Kyprianou_Ch05_canonicalPositivePoissonJumpFibreV1WeightedV1
import Theorems.hex_48.hex_b8.Thm_Kyprianou_Ch05_positivePoissonFixedTimeSliceZeroV1GenericV1
import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    {Λ : Type} [MeasurableSpace Λ]
    (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (d : ℝ) (hdrift : 0 ≤ d) (t : NNReal) (ht : 0 < t) :
    let X := fun (s : NNReal) (w : Λ) =>
      d * (s : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (s : ℝ) ×ˢ {y : E | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ᵐ w ∂Q, Function.leftLim (fun s => X s w) t = X t w := by
  dsimp only
  filter_upwards [canonicalPositivePoissonJumpFibreV1WeightedV1 q hq Q Pi K Z hd hint d hdrift,
    positivePoissonFixedTimeSliceZeroV1GenericV1 Q Pi K Z hd (t : ℝ)] with w hj hz
  have h := hj t ht
  have hzero : poissonRandomMeasure K Z w ({(t : ℝ)} ×ˢ {y : E | 0 < q y}) = 0 :=
    measure_mono_null (Set.prod_mono le_rfl (subset_univ _)) hz
  rw [Measure.restrict_eq_zero.mpr hzero,lintegral_zero_measure,ENNReal.toReal_zero] at h
  exact (sub_eq_zero.mp h).symm
