-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg33848
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T10:53:34.921504+00:00
-- url     : https://prove2.me/submissions/22e1c873-aa92-4ae3-8993-b16862586b44

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_75.Thm_OAI_UniversalTensorSquare_sg18924
import Theorems.hex_59.hex_31.Thm_OAI_UniversalTensorSquare_sg19624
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

lemma sg33848_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,5,4,4,4,2,1,1,1] := by
  exact rowSquare_join (by decide) sg19624 sg18924

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg33848_oai := @OAI.UniversalTensorSquare.sg33848_oai
