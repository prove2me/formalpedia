-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg32147
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T01:53:47.209221+00:00
-- url     : https://prove2.me/submissions/5688b76b-1601-498f-9bff-fe33c27be387

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3b.hex_fe.Thm_OAI_UniversalTensorSquare_sg14312
import Theorems.hex_48.hex_ae.Thm_OAI_UniversalTensorSquare_sg21345

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes79
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 79. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg32147_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,9,8,8,8,2,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg14312 sg21345

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg32147_oai := @OAI.UniversalTensorSquare.sg32147_oai
