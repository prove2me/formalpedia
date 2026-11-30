-- Prove2me | solution 1 for Kyprianou.Ch05.pointFamilyRegionLintegralMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-26T18:19:38.489714+00:00
-- url     : https://prove2.me/submissions/17056e16-f9b5-48e8-9e65-a88add9de4d7

import Mathlib
import Theorems.hex_fb.hex_a2.Thm_Kyprianou_Ch05_pointFamilyAllRegionEvalMeasurableV1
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
    {Omega E : Type} [MeasurableSpace E]
    (m : Measure E) [SigmaFinite m]
    (K : ℕ → Omega → ℕ) (Z : ℕ → ℕ → Omega → E)
    (R : Set E) (hR : MeasurableSet R) (g : E → ENNReal) (hg : Measurable g) :
    Measurable[prmEvalSigma K Z m R] (fun w => ∫⁻ z in R, g z ∂(poissonRandomMeasure K Z w)) := by
  have hM : Measurable[prmEvalSigma K Z m R]
      (fun w => (poissonRandomMeasure K Z w).restrict R) := by
    apply Measure.measurable_of_measurable_coe
    intro C hC
    simp only [Measure.restrict_apply hC]
    exact pointFamilyAllRegionEvalMeasurableV1 m K Z R (C ∩ R)
      (hC.inter hR) inter_subset_right
  exact (Measure.measurable_lintegral hg).comp hM
