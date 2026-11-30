-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg13506
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:17:47.250194+00:00
-- url     : https://prove2.me/submissions/90f138e6-24df-4339-9a9b-84ba5910a8d1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_4d.hex_37.Thm_OAI_UniversalTensorSquare_sg6919
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes32
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 32. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg13506_oai : RowSquare [12,3,2,2,2,2,2,1] [5,5,5,5,5,1] := by
  exact rowSquare_join (by decide) sg74 sg6919

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg13506_oai := @OAI.UniversalTensorSquare.sg13506_oai
