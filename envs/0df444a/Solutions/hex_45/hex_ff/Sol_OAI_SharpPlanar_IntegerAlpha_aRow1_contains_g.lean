-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.aRow1_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T22:51:40.460705+00:00
-- url     : https://prove2.me/submissions/abb6ccdd-8819-4cf6-a317-633343d3a75e

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_05.hex_49.Thm_OAI_SharpPlanar_IntegerAlpha_a1_0_contains_g
import Theorems.hex_d7.hex_9c.Thm_OAI_SharpPlanar_IntegerAlpha_a1_1_contains_g
import Theorems.hex_58.hex_ff.Thm_OAI_SharpPlanar_IntegerAlpha_a1_2_contains_g
import Theorems.hex_f2.hex_62.Thm_OAI_SharpPlanar_IntegerAlpha_a1_3_contains_g
import Theorems.hex_42.hex_56.Thm_OAI_SharpPlanar_IntegerAlpha_a1_4_contains_g
import Theorems.hex_6e.hex_a4.Thm_OAI_SharpPlanar_IntegerAlpha_a1_5_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma aRow1_contains_g_oai (j : Fin 6) : (aRow1 j).Contains (basisAlpha 1 j.val) := by
  fin_cases j
  · exact a1_0_contains_g
  · exact a1_1_contains_g
  · exact a1_2_contains_g
  · exact a1_3_contains_g
  · exact a1_4_contains_g
  · exact a1_5_contains_g
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.aRow1_contains_g_oai := @OAI.SharpPlanar.IntegerAlpha.aRow1_contains_g_oai
