-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg21982
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T00:57:28.866681+00:00
-- url     : https://prove2.me/submissions/7241f29d-0a3b-4137-b95f-4eb8fc1f7c45

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg1038
import Theorems.hex_71.hex_fd.Thm_OAI_UniversalTensorSquare_sg6409
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 15. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg6813 : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [5,5,3,3,3,1] := by
  exact rowSquare_join (by decide) sg1038 sg915

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes53
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 53. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg21982_oai : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,6,6,5,3,1,1,1] := by
  exact rowSquare_join (by decide) sg6409 sg6813

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg21982_oai := @OAI.UniversalTensorSquare.sg21982_oai
