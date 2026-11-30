-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg42339
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T18:55:44.013206+00:00
-- url     : https://prove2.me/submissions/a5b03fd3-94c4-48b4-acde-794ddfff321c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_f2.hex_d8.Thm_OAI_UniversalTensorSquare_sg19623
import Theorems.hex_63.hex_15.Thm_OAI_UniversalTensorSquare_sg3589
import Theorems.hex_1e.hex_3d.Thm_OAI_UniversalTensorSquare_sg891
import Definitions.hex_62.hex_e8.Def_OAIQ259US001

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes5
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 5. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg2723 : RowSquare [7,3,1,1,1,1] [3,3,3,3,1,1] := by
  exact rowSquare_join (by decide) sg13 sg891

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes36
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 36. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg15095 : RowSquare [6,6,2,2,2,2,1,1,1,1,1,1,1,1,1] [7,7,5,5,3,2] := by
  exact rowSquare_join (by decide) sg2723 sg3589

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes46
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 46. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg19137 : RowSquare [7,7,2,2,2,2,1,1,1,1,1,1,1,1,1] [9,7,5,5,3,2] := by
  exact rowSquare_join (by decide) sg1 sg15095

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes104
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 104. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg42339_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,8,8,6,5,3,2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg19623 sg19137

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg42339_oai := @OAI.UniversalTensorSquare.sg42339_oai
