-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg34060
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T10:43:40.6658+00:00
-- url     : https://prove2.me/submissions/1d7e7325-3ee6-4783-8d7d-a244bf36b53a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_99.Thm_OAI_UniversalTensorSquare_sg17300
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes83
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 83. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg34060_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,7,7,5,4,3,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20516 sg17300

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg34060_oai := @OAI.UniversalTensorSquare.sg34060_oai
