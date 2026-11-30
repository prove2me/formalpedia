-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg34267
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:29:35.918494+00:00
-- url     : https://prove2.me/submissions/c7a53efd-2411-4c8c-8c2f-088f6dee3bdb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_99.Thm_OAI_UniversalTensorSquare_sg17300
import Theorems.hex_55.hex_c9.Thm_OAI_UniversalTensorSquare_sg20524
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes84
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 84. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg34267_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,8,5,3,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20524 sg17300

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg34267_oai := @OAI.UniversalTensorSquare.sg34267_oai
