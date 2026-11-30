-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg38285
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T15:52:17.423026+00:00
-- url     : https://prove2.me/submissions/dc851a7b-ba4a-4827-9d51-39a3cdd90b8f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_b1.Thm_OAI_UniversalTensorSquare_sg16705
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640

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

lemma sg38285_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,6,6,5,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20640 sg16705

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg38285_oai := @OAI.UniversalTensorSquare.sg38285_oai
