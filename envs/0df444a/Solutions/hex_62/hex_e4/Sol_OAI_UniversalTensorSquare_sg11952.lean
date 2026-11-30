-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg11952
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:44:00.680856+00:00
-- url     : https://prove2.me/submissions/eaf9c67c-b4b0-482b-bcb3-dfdd621794ed

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e4.hex_0e.Thm_OAI_UniversalTensorSquare_sg2550
import Theorems.hex_f1.hex_b4.Thm_OAI_UniversalTensorSquare_sg808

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

lemma sg11952_oai : RowSquare [8,6,2,2,2,2,1,1] [6,4,4,4,3,3] := by
  exact rowSquare_join (by decide) sg808 sg2550

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg11952_oai := @OAI.UniversalTensorSquare.sg11952_oai
