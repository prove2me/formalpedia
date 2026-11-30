-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg35404
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T11:41:34.261783+00:00
-- url     : https://prove2.me/submissions/b1daf7f0-5f61-41cd-ab1d-86d271e4251e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754
import Theorems.hex_fd.hex_7e.Thm_OAI_UniversalTensorSquare_sg2707
import Theorems.hex_3a.hex_e4.Thm_OAI_UniversalTensorSquare_sg271
import Theorems.hex_ca.hex_9f.Thm_OAI_UniversalTensorSquare_sg306
import Theorems.hex_53.hex_06.Thm_OAI_UniversalTensorSquare_sg373
import Theorems.hex_bb.hex_35.Thm_OAI_UniversalTensorSquare_sg390
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes8
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 8. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg3963 : RowSquare [5,3,3,2,2,1] [3,3,3,3,1,1,1,1] := by
  exact rowSquare_join (by decide) sg306 sg271

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 10. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg4539 : RowSquare [10,3,2,1] [4,4,4,4] := by
  exact rowSquare_join (by decide) sg390 sg373

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes30
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 30. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg12926 : RowSquare [7,6,2,2,1,1,1,1,1,1,1,1,1] [3,3,3,3,3,2,2,2,2,1,1,1] := by
  exact rowSquare_join (by decide) sg1754 sg2707

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes37
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 37. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg15678 : RowSquare [9,8,2,2,1,1,1,1,1,1,1,1,1] [4,4,4,4,3,2,2,2,2,1,1,1] := by
  exact rowSquare_join (by decide) sg13 sg12926

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes50
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 50. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg20909 : RowSquare [6,5,4,3,3,2,1,1,1,1,1,1,1,1,1] [7,7,7,7,1,1,1,1] := by
  exact rowSquare_join (by decide) sg3963 sg4539

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes87
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 87. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg35404_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,11,4,3,3,3,2,1,1,1] := by
  exact rowSquare_join (by decide) sg15678 sg20909

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg35404_oai := @OAI.UniversalTensorSquare.sg35404_oai
