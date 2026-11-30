-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg33975
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T09:31:17.590149+00:00
-- url     : https://prove2.me/submissions/c5cc7ef7-7a00-4851-8735-e36f91b6db99

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_09.hex_75.Thm_OAI_UniversalTensorSquare_sg18286
import Theorems.hex_8b.hex_98.Thm_OAI_UniversalTensorSquare_sg20356

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes83
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 83. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg33975_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,8,3,3,3,2,1,1,1] := by
  exact rowSquare_join (by decide) sg18286 sg20356

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg33975_oai := @OAI.UniversalTensorSquare.sg33975_oai
