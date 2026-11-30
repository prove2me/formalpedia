-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.bRow6_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T23:03:40.904747+00:00
-- url     : https://prove2.me/submissions/1f4ac60c-0c34-4579-a490-47b189909336

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_f9.hex_e9.Thm_OAI_SharpPlanar_IntegerAlpha_b6_0_contains_g
import Theorems.hex_dd.hex_0e.Thm_OAI_SharpPlanar_IntegerAlpha_b6_1_contains_g
import Theorems.hex_61.hex_63.Thm_OAI_SharpPlanar_IntegerAlpha_b6_2_contains_g
import Theorems.hex_48.hex_bc.Thm_OAI_SharpPlanar_IntegerAlpha_b6_3_contains_g
import Theorems.hex_06.hex_33.Thm_OAI_SharpPlanar_IntegerAlpha_b6_4_contains_g
import Theorems.hex_be.hex_79.Thm_OAI_SharpPlanar_IntegerAlpha_b6_5_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma bRow6_contains_g_oai (j : Fin 6) : (bRow6 j).Contains (basisBeta 6 j.val) := by
  fin_cases j
  · exact b6_0_contains_g
  · exact b6_1_contains_g
  · exact b6_2_contains_g
  · exact b6_3_contains_g
  · exact b6_4_contains_g
  · exact b6_5_contains_g
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.bRow6_contains_g_oai := @OAI.SharpPlanar.IntegerAlpha.bRow6_contains_g_oai
