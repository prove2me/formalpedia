-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg34607
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:29:44.210012+00:00
-- url     : https://prove2.me/submissions/b00dd5eb-a82f-4d1d-8649-c8cc4a1a7353

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_25.Thm_OAI_UniversalTensorSquare_sg16690
import Theorems.hex_dc.hex_1d.Thm_OAI_UniversalTensorSquare_sg20649
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes85
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 85. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg34607_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,10,10,2,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20649 sg16690

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg34607_oai := @OAI.UniversalTensorSquare.sg34607_oai
