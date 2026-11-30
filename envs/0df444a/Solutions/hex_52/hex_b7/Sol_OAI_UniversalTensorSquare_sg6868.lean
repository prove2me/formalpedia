-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg6868
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T21:13:26.102571+00:00
-- url     : https://prove2.me/submissions/9a80a2bc-08b2-46f0-9d9b-59b40de37542

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg838
import Theorems.hex_5c.hex_b6.Thm_OAI_UniversalTensorSquare_sg880
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 15. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg6868_oai : RowSquare [5,4,2,2,2,2,2,1] [5,3,2,2,2,2,2,2] := by
  exact rowSquare_join (by decide) sg838 sg880

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg6868_oai := @OAI.UniversalTensorSquare.sg6868_oai
