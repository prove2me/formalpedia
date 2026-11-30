-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg34708
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T10:09:41.138199+00:00
-- url     : https://prove2.me/submissions/870bf8dd-fc1e-4e0d-a6d1-73ec5429ff93

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e9.hex_52.Thm_OAI_UniversalTensorSquare_sg17323
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes85
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 85. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg34708_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,6,5,5,4,3,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20512 sg17323

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg34708_oai := @OAI.UniversalTensorSquare.sg34708_oai
