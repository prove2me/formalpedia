-- Prove2me | solution 1 for Kyprianou.Ch05.canonicalPositivePoissonJumpFibreV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:57:52.312784+00:00
-- url     : https://prove2.me/submissions/652a8240-f5ae-4f58-ae1d-08ab8bc6a6e5

import Theorems.hex_f3.hex_23.Thm_Kyprianou_Ch05_positivePoissonPathIncrementStripV1WeightedV1
import Theorems.hex_a3.hex_12.Thm_Kyprianou_Ch05_positivePoissonAllTimeMassFiniteV1WeightedV1
import Theorems.hex_be.hex_21.Thm_Kyprianou_Ch05_canonicalPositivePoissonCadlagMonotoneV1WeightedV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_55.hex_b7.Thm_Kyprianou_Ch05_positiveStripShrinkingLeftLimitV1WeightedV1
import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
theorem solution
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (d : ℝ) (hdrift : 0 ≤ d) :
    let X := fun (t : NNReal) (w : Lambda) =>
      d * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ᵐ w ∂Q, ∀ t : NNReal, 0 < t →
      X t w - Function.leftLim (fun s => X s w) t =
        (∫⁻ z in {(t : ℝ)} ×ˢ ({y : E | 0 < q y}), ENNReal.ofReal (q z.2)
          ∂(poissonRandomMeasure K Z w)).toReal := by
  dsimp only
  filter_upwards [positivePoissonPathIncrementStripV1WeightedV1 q hq Q Pi K Z hd hint d,
    positivePoissonAllTimeMassFiniteV1WeightedV1 q hq Q Pi K Z hd hint,
    canonicalPositivePoissonCadlagMonotoneV1WeightedV1 q hq Q Pi K Z hd hint d hdrift] with w hi hf hc
  intro t ht
  let X := fun s : NNReal => d*(s : ℝ)+(∫⁻ z in Ioc (0 : ℝ) (s : ℝ) ×ˢ ({y : E | 0 < q y}),
    ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
  let f := fun s : NNReal => (∫⁻ z in Ioc (s : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
    ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
  letI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hL : Tendsto (fun s => X t - X s) (nhdsWithin t (Iio t))
      (nhds (X t - Function.leftLim X t)) := tendsto_const_nhds.sub (hc.1.tendsto_leftLim t)
  have hD : Tendsto (fun s : NNReal => d*((t : ℝ)-(s : ℝ))) (nhdsWithin t (Iio t))
      (nhds 0) := by
    have h : Continuous (fun s : NNReal => d*((t : ℝ)-(s : ℝ))) := by fun_prop
    have htend := (h.continuousWithinAt (s := Iio t) (x := t)).tendsto
    simpa only [sub_self,mul_zero] using htend
  have hR := positiveStripShrinkingLeftLimitV1WeightedV1 q hq (poissonRandomMeasure K Z w) t ht (hf t)
  have hEq : (fun s => X t - X s) =ᶠ[nhdsWithin t (Iio t)]
      (fun s => d*((t : ℝ)-(s : ℝ))+f s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hi s t hs.le
  have h := (hD.add hR).congr' hEq.symm
  simp only [zero_add] at h
  exact tendsto_nhds_unique hL h
