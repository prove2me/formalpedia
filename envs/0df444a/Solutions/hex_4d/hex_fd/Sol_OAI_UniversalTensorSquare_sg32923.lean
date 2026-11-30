-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg32923
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T04:04:40.599272+00:00
-- url     : https://prove2.me/submissions/b6b07a00-7548-4997-b061-ddb9de2c5213

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_09.hex_75.Thm_OAI_UniversalTensorSquare_sg18286
import Theorems.hex_a6.hex_94.Thm_OAI_UniversalTensorSquare_sg20342

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes80
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 80. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg32923_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,8,8,5,3,3,2,1,1,1] := by
  exact rowSquare_join (by decide) sg18286 sg20342

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg32923_oai := @OAI.UniversalTensorSquare.sg32923_oai
