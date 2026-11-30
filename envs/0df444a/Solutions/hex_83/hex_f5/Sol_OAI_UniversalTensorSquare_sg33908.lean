-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg33908
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T09:30:47.737451+00:00
-- url     : https://prove2.me/submissions/8a79f103-220f-46db-aa43-880e728efe57

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f0.hex_18.Thm_OAI_UniversalTensorSquare_sg19207
import Theorems.hex_e7.hex_0d.Thm_OAI_UniversalTensorSquare_sg19620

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

lemma sg33908_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,6,5,4,3,1,1,1,1] := by
  exact rowSquare_join (by decide) sg19620 sg19207

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg33908_oai := @OAI.UniversalTensorSquare.sg33908_oai
