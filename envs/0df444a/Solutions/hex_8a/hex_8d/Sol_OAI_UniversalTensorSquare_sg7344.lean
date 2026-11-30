-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg7344
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T21:34:01.877905+00:00
-- url     : https://prove2.me/submissions/0047939d-ae82-46ff-8568-6b3f12e4f52b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_24.Thm_OAI_UniversalTensorSquare_sg1329
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 0. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg622 : RowSquare [5,2,1,1] [3,3,2,1] := by
  exact rowSquare_join (by decide) sg4 sg67

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes17
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 17. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg7344_oai : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [5,5,3,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg622 sg1329

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg7344_oai := @OAI.UniversalTensorSquare.sg7344_oai
