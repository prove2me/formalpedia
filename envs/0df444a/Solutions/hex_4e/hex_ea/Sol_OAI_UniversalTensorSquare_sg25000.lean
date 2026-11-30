-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg25000
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-16T06:49:28.039314+00:00
-- url     : https://prove2.me/submissions/f7adc8c1-cb78-45fd-ac68-c63c40d36dd3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_39.hex_27.Thm_OAI_UniversalTensorSquare_sg10242
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes61
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 61. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg25000_oai : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,6,5,4,2,1,1,1] := by
  exact rowSquare_join (by decide) sg8427 sg10242

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg25000_oai := @OAI.UniversalTensorSquare.sg25000_oai
