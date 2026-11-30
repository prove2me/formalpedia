-- Prove2me | solution 1 for Kyprianou.Ch05.positivePoissonFixedTimeSliceZeroV1GenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:00:49.603071+00:00
-- url     : https://prove2.me/submissions/647f9db6-498b-451d-94b9-313d1ab3b20b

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
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (t : ℝ) :
    ∀ᵐ w ∂Q, poissonRandomMeasure K Z w ({t} ×ˢ (univ : Set E)) = 0 := by
  let R : Set (ℝ × E) := {t} ×ˢ univ
  have hR : MeasurableSet R := (measurableSet_singleton t).prod MeasurableSet.univ
  have hm := measurable_poissonRandomMeasure_apply hd.measurable_count hd.measurable_point hR
  have he := lintegral_poissonRandomMeasure_apply hd hR
  have hz : ((volume : Measure ℝ).prod Pi) R = 0 := by
    simp [R,Measure.prod_prod]
  rw [hz] at he
  exact (lintegral_eq_zero_iff hm).mp he
