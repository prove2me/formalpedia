-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg23612
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:38:16.006135+00:00
-- url     : https://prove2.me/submissions/0af9d2c4-6fa2-430b-b6f2-793fea3225d9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_90.Thm_OAI_UniversalTensorSquare_sg7780
import Theorems.hex_48.hex_b4.Thm_OAI_UniversalTensorSquare_sg8282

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

lemma sg23612_oai : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [10,10,4,3,3,3,2,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg7780 sg8282

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg23612_oai := @OAI.UniversalTensorSquare.sg23612_oai
