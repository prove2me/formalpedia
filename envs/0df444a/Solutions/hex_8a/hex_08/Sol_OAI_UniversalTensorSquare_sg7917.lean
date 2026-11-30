-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg7917
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T21:58:07.0802+00:00
-- url     : https://prove2.me/submissions/62d245e3-d88e-4e90-ad4c-13c710a60420

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_14.hex_3a.Thm_OAI_UniversalTensorSquare_sg46
import Theorems.hex_22.hex_19.Thm_OAI_UniversalTensorSquare_sg839
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 1. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg737 : RowSquare [3,2,1,1,1,1,1] [4,3,1,1,1] := by
  exact rowSquare_join (by decide) sg32 sg46

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 18. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg7917_oai : RowSquare [7,5,2,2,2,1,1] [6,5,3,2,2,1,1] := by
  exact rowSquare_join (by decide) sg839 sg737

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg7917_oai := @OAI.UniversalTensorSquare.sg7917_oai
