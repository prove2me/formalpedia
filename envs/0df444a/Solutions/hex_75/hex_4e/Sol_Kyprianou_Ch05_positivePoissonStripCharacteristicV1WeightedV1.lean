-- Prove2me | solution 1 for Kyprianou.Ch05.positivePoissonStripCharacteristicV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:49.539542+00:00
-- url     : https://prove2.me/submissions/ed082092-c8e2-49be-8a81-3c137f52d840

import Mathlib
import Theorems.hex_55.hex_26.Thm_Kyprianou_poissonRandomMeasureIntegralLaws
import Theorems.hex_7b.hex_9b.Thm_Kyprianou_Ch05_positivePoissonStripTruncatedIntegrableV1WeightedV1
import Theorems.hex_c2.hex_21.Thm_Kyprianou_Ch05_positivePoissonStripRealIntegralV1WeightedV1
import Theorems.hex_82.hex_90.Thm_Kyprianou_Ch05_positivePoissonStripExponentProductV1WeightedV1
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
    (s t u : ℝ) (hst : s ≤ t) :
    charFun (Q.map (fun w => (∫⁻ z in Ioc s t ×ˢ ({y : E | 0 < q y}),
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal)) u =
      Complex.exp (((t-s : ℝ) : ℂ) * ∫ y in ({y : E | 0 < q y}),
        (Complex.exp (Complex.I * ((u*q y : ℝ) : ℂ)) - 1) ∂Pi) := by
  classical
  let g : ℝ × E → ℝ := (Ioc s t ×ˢ ({y : E | 0 < q y})).indicator (fun z : ℝ × E => q z.2)
  have hg : Measurable g := (hq.comp measurable_snd).indicator (measurableSet_Ioc.prod (measurableSet_lt (measurable_const : Measurable (fun _ : E => (0 : ℝ))) hq))
  have hc := (Kyprianou.poissonRandomMeasureIntegralLaws Q
    ((volume : Measure ℝ).prod Pi) K Z hd g hg).2.1
      (positivePoissonStripTruncatedIntegrableV1WeightedV1 q hq Pi hint s t) u
  have he : (fun w => ∫ z, g z ∂(poissonRandomMeasure K Z w)) =
      (fun w => (∫⁻ z in Ioc s t ×ˢ ({y : E | 0 < q y}),
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal) :=
    funext fun w => positivePoissonStripRealIntegralV1WeightedV1 q hq (poissonRandomMeasure K Z w) s t
  rw [← he, hc]
  congr 1
  exact positivePoissonStripExponentProductV1WeightedV1 q hq Pi s t u hst
