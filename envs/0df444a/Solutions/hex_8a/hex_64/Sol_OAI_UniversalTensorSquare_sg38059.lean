-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg38059
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T15:30:38.481192+00:00
-- url     : https://prove2.me/submissions/8d2d8611-4f70-4c2b-b592-46cba8cdcfe2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d3.hex_21.Thm_OAI_UniversalTensorSquare_sg17429
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes93
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 93. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg38059_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,6,6,6,6,3,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20508 sg17429

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg38059_oai := @OAI.UniversalTensorSquare.sg38059_oai
