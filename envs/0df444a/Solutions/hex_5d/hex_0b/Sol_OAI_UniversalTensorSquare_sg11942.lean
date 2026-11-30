-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg11942
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T20:52:47.468695+00:00
-- url     : https://prove2.me/submissions/ce0c57ce-7057-4f6e-8202-55889537c5d6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e2.hex_e1.Thm_OAI_UniversalTensorSquare_sg2583
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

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

lemma sg762 : RowSquare [3,3,1,1,1,1] [2,2,2,2,2] := by
  exact rowSquare_join (by decide) sg32 sg32

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes28
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 28. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg11942_oai : RowSquare [8,6,2,2,2,2,1,1] [6,4,4,3,3,1,1,1,1] := by
  exact rowSquare_join (by decide) sg762 sg2583

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg11942_oai := @OAI.UniversalTensorSquare.sg11942_oai
