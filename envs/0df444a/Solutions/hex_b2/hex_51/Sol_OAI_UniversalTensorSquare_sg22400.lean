-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg22400
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-14T04:51:59.979909+00:00
-- url     : https://prove2.me/submissions/889b4773-b008-4fc2-ab52-ba9db227eadb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fa.hex_1b.Thm_OAI_UniversalTensorSquare_sg6315
import Theorems.hex_eb.hex_c0.Thm_OAI_UniversalTensorSquare_sg7351

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes54
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 54. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg22400_oai : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,9,8,2,2,2,2,2,2,1] := by
  exact rowSquare_join (by decide) sg6315 sg7351

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg22400_oai := @OAI.UniversalTensorSquare.sg22400_oai
