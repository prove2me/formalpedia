-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.b7_5_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T04:45:27.688189+00:00
-- url     : https://prove2.me/submissions/2b97f6ec-8359-4a35-a798-41a0342c0176

import Mathlib
import Definitions.hex_83.hex_e1.Def_OAIQ098G080
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_c8.hex_70.Thm_OAI_SharpPlanar_IntegerBasis_betaBox_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma b7_5_contains_g_oai : b7_5.Contains (basisBeta 7 5) := by
  have he : betaBox 7 5 = b7_5 := by decide +kernel
  rw [← he]
  exact betaBox_contains_g 7 5
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.b7_5_contains_g_oai := @OAI.SharpPlanar.IntegerAlpha.b7_5_contains_g_oai
