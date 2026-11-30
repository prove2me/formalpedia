-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg22131
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:05:38.652486+00:00
-- url     : https://prove2.me/submissions/4f41f148-bbf6-4c43-a7ab-182aa9be5c8f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_05.hex_43.Thm_OAI_UniversalTensorSquare_sg6472
import Theorems.hex_a0.hex_80.Thm_OAI_UniversalTensorSquare_sg6691

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes53
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 53. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg22131_oai : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,6,6,4,4,4,4,1,1] := by
  exact rowSquare_join (by decide) sg6472 sg6691

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg22131_oai := @OAI.UniversalTensorSquare.sg22131_oai
