-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg19628
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T20:14:55.453194+00:00
-- url     : https://prove2.me/submissions/40195efb-0291-4653-91ef-6e561f976e8a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_34.hex_5e.Thm_OAI_UniversalTensorSquare_sg3533
import Theorems.hex_d7.hex_9e.Thm_OAI_UniversalTensorSquare_sg4158

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes47
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 47. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg19628_oai : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [7,5,5,5,5,1,1,1,1] := by
  exact rowSquare_join (by decide) sg3533 sg4158

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg19628_oai := @OAI.UniversalTensorSquare.sg19628_oai
