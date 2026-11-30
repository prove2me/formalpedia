-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg38199
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T15:41:35.475194+00:00
-- url     : https://prove2.me/submissions/1f724289-4b28-4a4f-8af9-9059a03fd9f1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f6.hex_6b.Thm_OAI_UniversalTensorSquare_sg17423
import Theorems.hex_ce.hex_89.Thm_OAI_UniversalTensorSquare_sg20515

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes94
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 94. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg38199_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,7,7,7,4,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20515 sg17423

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg38199_oai := @OAI.UniversalTensorSquare.sg38199_oai
