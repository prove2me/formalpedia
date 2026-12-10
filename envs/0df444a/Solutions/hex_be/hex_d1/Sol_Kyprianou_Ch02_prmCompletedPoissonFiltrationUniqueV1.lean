-- Prove2me | solution 1 for Kyprianou.Ch02.prmCompletedPoissonFiltrationUniqueV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T15:38:30.273386+00:00
-- url     : https://prove2.me/submissions/72c31f95-d267-4126-b201-6d62dbb2d154

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false


/-!
  The completed Poisson filtration is UNIQUE.

  Clause 4 of `IsCompletedPoissonFiltration` makes it the LEAST filtration containing the past
  strip counts, the null measurable sets, and right-continuous.  Two filtrations with those
  three properties therefore dominate each other, hence are equal.

  Local copy: identical body to the platform file, the only difference is the import line
  (`Shadows.ShFiltration` here, `Definitions.Def_Kyprianou_Ch02_CompletedPoissonFiltration`
  on the platform); the two modules have byte-identical bodies.
-/

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (ℱ G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ)
    (hG : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N G) :
    ℱ = G := by
  have h1 : ℱ ≤ G := hℱ.2.2.2 G hG.1 hG.2.1 hG.2.2.1
  have h2 : G ≤ ℱ := hG.2.2.2 ℱ hℱ.1 hℱ.2.1 hℱ.2.2.1
  exact le_antisymm h1 h2
