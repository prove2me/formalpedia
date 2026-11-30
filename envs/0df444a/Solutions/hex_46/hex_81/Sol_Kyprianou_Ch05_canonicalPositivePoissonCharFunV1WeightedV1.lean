-- Prove2me | solution 1 for Kyprianou.Ch05.canonicalPositivePoissonCharFunV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:48.509049+00:00
-- url     : https://prove2.me/submissions/0cc07692-80b5-4a36-87a5-3da861425efe

import Mathlib
import Theorems.hex_75.hex_4e.Thm_Kyprianou_Ch05_positivePoissonStripCharacteristicV1WeightedV1
import Theorems.hex_02.hex_59.Thm_Kyprianou_Ch05_positivePoissonStripMeasurableAmbientV1WeightedV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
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
    (d : ℝ) (t : NNReal) (u : ℝ) :
    charFun (Q.map (fun w => d*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal)) u =
      Complex.exp (((t : ℝ) : ℂ) *
        (∫ y in ({y : E | 0 < q y}), (Complex.exp (Complex.I * ((u*q y : ℝ) : ℂ)) - 1) ∂Pi)
        + ((d*(t : ℝ)*u : ℝ) : ℂ)*Complex.I) := by
  let G : Lambda → ℝ := fun w => (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
    ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
  have hm : Measurable G := positivePoissonStripMeasurableAmbientV1WeightedV1 q hq Q Pi K Z hd hint 0 t
  have he : Q.map (fun w => d*(t : ℝ)+G w) =
      (Q.map G).map (fun y => d*(t : ℝ)+y) := (Measure.map_map (by fun_prop) hm).symm
  change charFun (Q.map (fun w => d*(t : ℝ)+G w)) u = _
  rw [he,charFun_map_const_add]
  have hc := positivePoissonStripCharacteristicV1WeightedV1 q hq Q Pi K Z hd hint 0 t u t.coe_nonneg
  change charFun (Q.map G) u = _ at hc
  rw [hc,← Complex.exp_add]
  congr 1
  simp [Real.inner_apply]
  <;> ring
