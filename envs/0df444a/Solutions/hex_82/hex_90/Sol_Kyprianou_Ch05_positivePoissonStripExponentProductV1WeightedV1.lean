-- Prove2me | solution 1 for Kyprianou.Ch05.positivePoissonStripExponentProductV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:37:44.331797+00:00
-- url     : https://prove2.me/submissions/ae8572ae-701f-49d2-b0da-177284af213b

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
    (Pi : Measure E) [SigmaFinite Pi] (s t u : ℝ) (hst : s ≤ t) :
    (∫ z : ℝ × E, Complex.exp (Complex.I *
      ((u * (Ioc s t ×ˢ ({y : E | 0 < q y})).indicator (fun z : ℝ × E => q z.2) z : ℝ) : ℂ)) - 1
        ∂((volume : Measure ℝ).prod Pi)) =
      ((t-s : ℝ) : ℂ) * ∫ y in ({y : E | 0 < q y}),
        (Complex.exp (Complex.I * ((u*q y : ℝ) : ℂ)) - 1) ∂Pi := by
  classical
  let R := Ioc s t ×ˢ ({y : E | 0 < q y})
  let g : E → ℂ := fun y => Complex.exp (Complex.I * ((u*q y : ℝ) : ℂ)) - 1
  have he : (fun z : ℝ × E => Complex.exp (Complex.I *
      ((u * R.indicator (fun z : ℝ × E => q z.2) z : ℝ) : ℂ)) - 1) =
      R.indicator (fun z => (1 : ℂ) * g z.2) := by
    funext z
    by_cases hz : z ∈ R <;> simp [R,g,Set.indicator,hz] at *
  change (∫ z, Complex.exp (Complex.I * ((u * R.indicator (fun z : ℝ × E => q z.2) z : ℝ) : ℂ)) - 1
    ∂((volume : Measure ℝ).prod Pi)) = _
  rw [he,integral_indicator (measurableSet_Ioc.prod (measurableSet_lt (measurable_const : Measurable (fun _ : E => (0 : ℝ))) hq)),
    setIntegral_prod_mul (fun _ : ℝ => (1 : ℂ)) g (Ioc s t) (({y : E | 0 < q y}))]
  simp [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hst),g]
