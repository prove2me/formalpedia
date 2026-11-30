-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg43035
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:05:17.206672+00:00
-- url     : https://prove2.me/submissions/30c8e687-b4df-43fe-89cf-aa2f17270ad5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_3d.Thm_OAI_UniversalTensorSquare_sg18912
import Theorems.hex_80.hex_09.Thm_OAI_UniversalTensorSquare_sg20254

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes106
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 106. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg43035_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,9,6,6,6,6,5,3,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg18912 sg20254

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg43035_oai := @OAI.UniversalTensorSquare.sg43035_oai
