-- Prove2me | solution 1 for OAI.Laughlin.Certificate.source_gram_21_15_7_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T09:47:29.962302+00:00
-- url     : https://prove2.me/submissions/fb0841f8-75ac-4bad-896e-5e6ff9e5778f

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Theorems.hex_cc.hex_41.Thm_OAI_Laughlin_Certificate_source_gram_21_7_15_s50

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
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_GramData21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_gram_21_15_7_s50_oai : Z 21 15 7 = (-154469034720000 : ℚ) := by
  rw [Z_symm]
  exact source_gram_21_7_15_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.source_gram_21_15_7_s50_oai := @OAI.Laughlin.Certificate.source_gram_21_15_7_s50_oai
