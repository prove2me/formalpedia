-- Prove2me | solution 1 for Kyprianou.Ch02.finiteRegionPRMFiniteSupportAllNaturalWindowsV2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T05:23:20.919727+00:00
-- url     : https://prove2.me/submissions/80621a32-71d9-46b7-bf05-3ae1e7bb11cc

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_5a.hex_be.Def_LevyStochCalc_Probability_IntegerValuedMeasure_F000
import Theorems.hex_8c.hex_74.Thm_Kyprianou_Ch02_finiteRegionPRMFiniteSupportAllNaturalWindowsV1
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤) :
    ∀ᵐ ω ∂P, ∀ T : ℕ, ∃ s : Finset (ℝ × ℝ),
      N.N ω ((Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) \ (s : Set (ℝ × ℝ))) = 0 :=
  Kyprianou.Ch02.finiteRegionPRMFiniteSupportAllNaturalWindowsV1 P ν N B hB hfinite
