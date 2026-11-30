-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg2228
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T01:02:37.820211+00:00
-- url     : https://prove2.me/submissions/41bd4283-e9cf-4a90-80ea-832956f2ad4a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_5c.hex_b6.Thm_OAI_UniversalTensorSquare_sg880

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes4
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 4. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg2228_oai : RowSquare [6,5,1,1] [4,2,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg4 sg880

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg2228_oai := @OAI.UniversalTensorSquare.sg2228_oai
