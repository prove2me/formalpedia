-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg6779
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T21:09:45.37877+00:00
-- url     : https://prove2.me/submissions/833d58a7-5c5f-4da7-b26b-436ca0a593c9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5d.hex_69.Thm_OAI_UniversalTensorSquare_sg1416
import Theorems.hex_31.hex_b0.Thm_OAI_UniversalTensorSquare_sg589
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 15. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg6779_oai : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [4,4,4,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg589 sg1416

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg6779_oai := @OAI.UniversalTensorSquare.sg6779_oai
