-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg10472
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:15:05.933437+00:00
-- url     : https://prove2.me/submissions/ac9d9311-73f8-4731-9368-6b642151134d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_f9.hex_6d.Thm_OAI_UniversalTensorSquare_sg6994

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes24
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 24. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg10472_oai : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [8,6,2,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg1 sg6994

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg10472_oai := @OAI.UniversalTensorSquare.sg10472_oai
