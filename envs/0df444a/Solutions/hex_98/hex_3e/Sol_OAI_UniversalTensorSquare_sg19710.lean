-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg19710
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:31:54.972832+00:00
-- url     : https://prove2.me/submissions/002ceaa4-fd3c-4b75-a086-6b80f1a4c929

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_83.hex_68.Thm_OAI_UniversalTensorSquare_sg3309
import Theorems.hex_a0.hex_40.Thm_OAI_UniversalTensorSquare_sg4428

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes47
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 47. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg19710_oai : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [8,7,5,5,5,1] := by
  exact rowSquare_join (by decide) sg3309 sg4428

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg19710_oai := @OAI.UniversalTensorSquare.sg19710_oai
