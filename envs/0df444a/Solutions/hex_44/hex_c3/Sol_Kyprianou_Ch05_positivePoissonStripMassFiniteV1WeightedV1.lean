-- Prove2me | solution 1 for Kyprianou.Ch05.positivePoissonStripMassFiniteV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:37:47.32908+00:00
-- url     : https://prove2.me/submissions/a954d1c5-c3fc-48aa-bd97-9440e0c544cd

import Mathlib
import Theorems.hex_55.hex_26.Thm_Kyprianou_poissonRandomMeasureIntegralLaws
import Theorems.hex_7b.hex_9b.Thm_Kyprianou_Ch05_positivePoissonStripTruncatedIntegrableV1WeightedV1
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
    (s t : ℝ) :
    ∀ᵐ w ∂Q, (∫⁻ z in Ioc s t ×ˢ ({y : E | 0 < q y}),
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)) < ⊤ := by
  classical
  let R := Ioc s t ×ˢ ({y : E | 0 < q y})
  have hR : MeasurableSet R := measurableSet_Ioc.prod (measurableSet_lt (measurable_const : Measurable (fun _ : E => (0 : ℝ))) hq)
  let g : ℝ × E → ℝ := R.indicator (fun z : ℝ × E => q z.2)
  have hg : Measurable g := (hq.comp measurable_snd).indicator hR
  have hn (z : ℝ × E) : 0 ≤ g z := by
    by_cases hz : z ∈ R
    · exact (show 0 < q z.2 from hz.2).le.trans_eq (by simp [g,hz])
    · simp [g,hz]
  have hi := (Kyprianou.poissonRandomMeasureIntegralLaws Q
    ((volume : Measure ℝ).prod Pi) K Z hd g hg).1.mpr
      (positivePoissonStripTruncatedIntegrableV1WeightedV1 q hq Pi hint s t)
  filter_upwards [hi] with w hw
  have hf := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mp hw.hasFiniteIntegral
  have he : (fun z => ENNReal.ofReal (g z)) = R.indicator (fun z => ENNReal.ofReal (q z.2)) := by
    funext z
    by_cases hz : z ∈ R <;> simp [g,Set.indicator,hz]
  rw [he,lintegral_indicator hR] at hf
  exact hf
