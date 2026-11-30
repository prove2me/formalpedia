-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg23573
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:57:21.811495+00:00
-- url     : https://prove2.me/submissions/e9ef8ff3-2f3f-4d9d-ad84-210888c41cf9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_30.hex_15.Thm_OAI_UniversalTensorSquare_sg10105
import Theorems.hex_79.hex_59.Thm_OAI_UniversalTensorSquare_sg6222

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes57
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 57. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg23573_oai : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [10,10,3,3,3,2,2,2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg6222 sg10105

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg23573_oai := @OAI.UniversalTensorSquare.sg23573_oai
