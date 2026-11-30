-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg34049
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T08:02:56.316507+00:00
-- url     : https://prove2.me/submissions/42c0f846-9216-409e-a614-0990c711da2a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5f.hex_91.Thm_OAI_UniversalTensorSquare_sg17335
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506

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

lemma sg34049_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,7,7,5,2,2,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20506 sg17335

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg34049_oai := @OAI.UniversalTensorSquare.sg34049_oai
