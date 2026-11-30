-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg20538
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:29:38.851921+00:00
-- url     : https://prove2.me/submissions/92b30208-cc1c-42bb-8fa4-323b850b3aef

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_14.hex_07.Thm_OAI_UniversalTensorSquare_sg1188
import Theorems.hex_3b.hex_5d.Thm_OAI_UniversalTensorSquare_sg8000

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes49
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 49. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg20538_oai : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [5,5,3,3,3,3,3,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg1188 sg8000

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg20538_oai := @OAI.UniversalTensorSquare.sg20538_oai
