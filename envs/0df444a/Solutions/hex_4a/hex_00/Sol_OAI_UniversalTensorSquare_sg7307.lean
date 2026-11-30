-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg7307
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T21:30:50.608362+00:00
-- url     : https://prove2.me/submissions/6cf16931-437e-4c64-8af9-2ecd5e8b85d3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033
import Theorems.hex_aa.hex_47.Thm_OAI_UniversalTensorSquare_sg889
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 16. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg7307_oai : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [4,4,3,3,3,1,1,1] := by
  exact rowSquare_join (by decide) sg889 sg1033

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg7307_oai := @OAI.UniversalTensorSquare.sg7307_oai
