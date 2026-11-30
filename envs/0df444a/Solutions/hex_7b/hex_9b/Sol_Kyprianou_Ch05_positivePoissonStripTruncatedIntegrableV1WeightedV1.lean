-- Prove2me | solution 1 for Kyprianou.Ch05.positivePoissonStripTruncatedIntegrableV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:37:44.354606+00:00
-- url     : https://prove2.me/submissions/bf5b1269-1749-4ce6-8d1b-a1f1162361ee

import Mathlib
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
    (Pi : Measure E) [SigmaFinite Pi]
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (s t : ℝ) :
    Integrable (fun z : ℝ × E => min (1 : ℝ)
      |(Ioc s t ×ˢ ({y : E | 0 < q y})).indicator (fun z : ℝ × E => q z.2) z|) ((volume : Measure ℝ).prod Pi) := by
  classical
  have htime : Integrable ((Ioc s t).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  have hmark := hint.indicator ((measurableSet_lt (measurable_const : Measurable (fun _ : E => (0 : ℝ))) hq))
  have hp := htime.mul_prod hmark
  convert hp using 1
  funext z
  by_cases hs : z.1 ∈ Ioc s t <;> by_cases hz : z.2 ∈ ({y : E | 0 < q y}) <;>
    simp [Set.indicator,Set.mem_prod,hs,hz]
