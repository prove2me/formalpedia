-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg16667
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T19:11:24.3984+00:00
-- url     : https://prove2.me/submissions/506ab84c-4a38-496e-a0f9-3a43cd25c343

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d0.hex_52.Thm_OAI_UniversalTensorSquare_sg3691
import Theorems.hex_b9.hex_0b.Thm_OAI_UniversalTensorSquare_sg4075

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes40
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 40. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg16667_oai : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [6,6,5,5,5,1,1,1,1] := by
  exact rowSquare_join (by decide) sg3691 sg4075

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg16667_oai := @OAI.UniversalTensorSquare.sg16667_oai
