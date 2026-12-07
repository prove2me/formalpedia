-- Prove2me | solution 2 for ProbabilityTheory.IsLevyMeasure.isLevyMeasure_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:44.596282+00:00
-- url     : https://prove2.me/submissions/4584a4be-1d4a-4b76-8104-c995bdaa7521

import Mathlib
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory Complex ComplexConjugate Finset Filter Topology Matrix ProbabilityTheory ProbabilityTheory.IsLevyMeasure
theorem solution {ν : Measure ℝ} :
    IsLevyMeasure ν ↔ ν {0} = 0 ∧ ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ⊤ := by 
  first | exact Iff.rfl | rfl | simp
