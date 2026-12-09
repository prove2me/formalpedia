-- Prove2me | solution 1 for Noba2021.Bridges.finiteStrictPositiveJumpExitC1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:13:02.867585+00:00
-- url     : https://prove2.me/submissions/edcc4a0a-beaa-46bd-b0e6-3534c9d36177

import Theorems.hex_8d.hex_81.Thm_Noba2021_Bridges_finitePositiveActualLevyDecompositionWithChapterEight
import Theorems.hex_c3.hex_34.Thm_Noba2021_Bridges_finiteStrictPositiveJumpExitC1FromSplit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (hV : ¬ BV M)
    (hfin : M.ν (Ioi 0) < ⊤) (hpos : 0 < M.ν (Ioi 0)) :
    ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧ ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) := by
  exact Noba2021.Bridges.finiteStrictPositiveJumpExitC1FromSplit M q a hq ha hV hfin hpos
    (Noba2021.Bridges.finitePositiveActualLevyDecompositionWithChapterEight M hfin hpos)
