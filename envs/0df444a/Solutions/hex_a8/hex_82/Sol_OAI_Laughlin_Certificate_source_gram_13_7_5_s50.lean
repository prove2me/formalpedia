-- Prove2me | solution 1 for OAI.Laughlin.Certificate.source_gram_13_7_5_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T05:33:48.608286+00:00
-- url     : https://prove2.me/submissions/ba379fd1-45a6-47b4-87d9-86bc94e9dbd8

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Theorems.hex_75.hex_3b.Thm_OAI_Laughlin_Certificate_source_gram_13_5_7_s50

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

theorem source_gram_13_7_5_s50_oai : Z 13 7 5 = (-907200 : ℚ) := by
  rw [Z_symm]
  exact source_gram_13_5_7_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.source_gram_13_7_5_s50_oai := @OAI.Laughlin.Certificate.source_gram_13_7_5_s50_oai
