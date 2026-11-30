-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg8467
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T22:21:33.731763+00:00
-- url     : https://prove2.me/submissions/b2c2c451-c137-466f-a155-3970a1f1079e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756
import Theorems.hex_6f.hex_7c.Thm_OAI_UniversalTensorSquare_sg551
import Definitions.hex_62.hex_e8.Def_OAIQ259US001

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 19. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg8467_oai : RowSquare [6,4,3,2,1,1,1,1,1,1] [4,4,4,3,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg551 sg1756

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg8467_oai := @OAI.UniversalTensorSquare.sg8467_oai
