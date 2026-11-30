-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg23632
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T01:11:47.605331+00:00
-- url     : https://prove2.me/submissions/e1950a62-c867-4948-8af4-abe81715f2a7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b4.hex_89.Thm_OAI_UniversalTensorSquare_sg7243
import Theorems.hex_bd.hex_41.Thm_OAI_UniversalTensorSquare_sg8638

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes57
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 57. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg23632_oai : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [10,10,4,4,3,3,2,2,1,1,1] := by
  exact rowSquare_join (by decide) sg7243 sg8638

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg23632_oai := @OAI.UniversalTensorSquare.sg23632_oai
