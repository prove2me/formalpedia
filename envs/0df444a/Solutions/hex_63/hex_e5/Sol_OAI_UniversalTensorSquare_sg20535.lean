-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg20535
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:36:43.55672+00:00
-- url     : https://prove2.me/submissions/5b41be49-839e-4918-bc9c-8c1cd378d889

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_60.Thm_OAI_UniversalTensorSquare_sg2704
import Theorems.hex_cf.hex_8f.Thm_OAI_UniversalTensorSquare_sg4837

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes49
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 49. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg20535_oai : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [5,5,3,3,3,2,2,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg2704 sg4837

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg20535_oai := @OAI.UniversalTensorSquare.sg20535_oai
