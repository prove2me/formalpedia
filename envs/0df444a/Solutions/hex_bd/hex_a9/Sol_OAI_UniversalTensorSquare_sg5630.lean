-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg5630
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T20:45:59.895684+00:00
-- url     : https://prove2.me/submissions/891b5ba3-aade-45d3-8379-32507fc5cc1e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_60.hex_4c.Thm_OAI_UniversalTensorSquare_sg372
import Theorems.hex_13.hex_f1.Thm_OAI_UniversalTensorSquare_sg909
import Definitions.hex_62.hex_e8.Def_OAIQ259US001

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes12
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 12. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg5630_oai : RowSquare [6,4,1,1,1,1,1,1,1,1] [7,7,2,1,1] := by
  exact rowSquare_join (by decide) sg372 sg909

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg5630_oai := @OAI.UniversalTensorSquare.sg5630_oai
