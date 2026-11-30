-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg34003
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T09:31:29.234767+00:00
-- url     : https://prove2.me/submissions/7c3cf479-ce10-44ef-9234-8567a6c7a930

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_65.hex_b8.Thm_OAI_UniversalTensorSquare_sg17213
import Theorems.hex_63.hex_e5.Thm_OAI_UniversalTensorSquare_sg20535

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

lemma sg34003_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,9,3,2,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg20535 sg17213

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg34003_oai := @OAI.UniversalTensorSquare.sg34003_oai
