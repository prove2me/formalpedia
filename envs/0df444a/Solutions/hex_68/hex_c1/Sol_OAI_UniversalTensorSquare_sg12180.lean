-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg12180
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:23:30.855186+00:00
-- url     : https://prove2.me/submissions/74725dfc-bf78-4874-92e0-016c06b97964

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_95.hex_ff.Thm_OAI_UniversalTensorSquare_sg2586
import Theorems.hex_d3.hex_78.Thm_OAI_UniversalTensorSquare_sg765

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes29
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 29. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg12180_oai : RowSquare [8,6,2,2,2,2,1,1] [7,7,2,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg765 sg2586

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg12180_oai := @OAI.UniversalTensorSquare.sg12180_oai
