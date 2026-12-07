-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.sigmaFinite_embedded
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T01:11:34.985386+00:00
-- url     : https://prove2.me/submissions/6410940e-9967-4570-ad53-1b6551f8e358

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_7f.hex_5d.Thm_Kyprianou_Ch10_Levy_levyMeasure_of_parameters
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite

open MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    (T : Kyprianou.Ch10.Mechanism.Parameters) :
    SigmaFinite (T.jumps.map ((↑) : ℝ≥0 → ℝ)) := by
  exact ProbabilityTheory.IsLevyMeasure.sigmaFinite
    (Kyprianou.Ch10.Levy.levyMeasure_of_parameters T).1
