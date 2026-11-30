-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg2909
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-16T15:42:15.630475+00:00
-- url     : https://prove2.me/submissions/b5717bce-fa4a-4c62-ac14-1f11d13cea79

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_d4.Thm_OAI_UniversalTensorSquare_sg35
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes6
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 6. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg2909_oai : RowSquare [8,2,2,1,1] [4,2,2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg35 sg586

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg2909_oai := @OAI.UniversalTensorSquare.sg2909_oai
