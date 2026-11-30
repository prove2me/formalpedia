-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg40758
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T15:55:44.332198+00:00
-- url     : https://prove2.me/submissions/c301a2dc-692a-4ce3-8ca3-d436bb700460

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_20.hex_ce.Thm_OAI_UniversalTensorSquare_sg8064
import Theorems.hex_0d.hex_58.Thm_OAI_UniversalTensorSquare_sg841
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes45
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 45. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg18714 : RowSquare [7,6,3,3,3,2,1,1,1,1,1,1,1] [10,5,5,5,5,1] := by
  exact rowSquare_join (by decide) sg841 sg8064

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes100
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 100. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg40758_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,8,8,4,3,2,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg20316 sg18714

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg40758_oai := @OAI.UniversalTensorSquare.sg40758_oai
