-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg1348
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:42:47.147722+00:00
-- url     : https://prove2.me/submissions/cc742a42-6896-4ead-b201-42a011a9be1d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_73.hex_2e.Thm_OAI_UniversalTensorSquare_sg520

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 2. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg1348_oai : RowSquare [6,1,1,1,1,1] [4,4,1,1,1] := by
  exact rowSquare_join (by decide) sg2 sg520

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg1348_oai := @OAI.UniversalTensorSquare.sg1348_oai
