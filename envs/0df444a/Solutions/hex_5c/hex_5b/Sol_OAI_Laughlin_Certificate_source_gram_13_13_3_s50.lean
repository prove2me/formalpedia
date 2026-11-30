-- Prove2me | solution 1 for OAI.Laughlin.Certificate.source_gram_13_13_3_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T05:24:52.128664+00:00
-- url     : https://prove2.me/submissions/bf2bbe03-8d65-4fc0-89c6-cba8f9f90e91

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Theorems.hex_b0.hex_5f.Thm_OAI_Laughlin_Certificate_source_gram_13_3_13_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_Symmetry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem Z_symm (D r s : ℕ) : Z D r s = Z D s r := by
  unfold Z
  congr 1
  apply List.map_congr_left
  intro A hA
  dsimp
  ring

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_GramData13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_gram_13_13_3_s50_oai : Z 13 13 3 = (291891600 : ℚ) := by
  rw [Z_symm]
  exact source_gram_13_3_13_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.source_gram_13_13_3_s50_oai := @OAI.Laughlin.Certificate.source_gram_13_13_3_s50_oai
