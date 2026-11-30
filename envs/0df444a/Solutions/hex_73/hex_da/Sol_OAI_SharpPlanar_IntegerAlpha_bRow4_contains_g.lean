-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.bRow4_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T23:01:32.79257+00:00
-- url     : https://prove2.me/submissions/8045c74d-6a3c-495b-af2e-951fb92e7be9

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_5f.hex_c1.Thm_OAI_SharpPlanar_IntegerAlpha_b4_0_contains_g
import Theorems.hex_e7.hex_70.Thm_OAI_SharpPlanar_IntegerAlpha_b4_1_contains_g
import Theorems.hex_d4.hex_15.Thm_OAI_SharpPlanar_IntegerAlpha_b4_2_contains_g
import Theorems.hex_0e.hex_cb.Thm_OAI_SharpPlanar_IntegerAlpha_b4_3_contains_g
import Theorems.hex_38.hex_86.Thm_OAI_SharpPlanar_IntegerAlpha_b4_4_contains_g
import Theorems.hex_67.hex_d3.Thm_OAI_SharpPlanar_IntegerAlpha_b4_5_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma bRow4_contains_g_oai (j : Fin 6) : (bRow4 j).Contains (basisBeta 4 j.val) := by
  fin_cases j
  · exact b4_0_contains_g
  · exact b4_1_contains_g
  · exact b4_2_contains_g
  · exact b4_3_contains_g
  · exact b4_4_contains_g
  · exact b4_5_contains_g
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.bRow4_contains_g_oai := @OAI.SharpPlanar.IntegerAlpha.bRow4_contains_g_oai
