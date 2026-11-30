-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree62_588All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T10:42:53.036216+00:00
-- url     : https://prove2.me/submissions/715ac879-76f1-43d2-a0bf-c4a70f6707d8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_23.hex_70.Def_OAIQ259US011
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_90.hex_51.Thm_OAI_UniversalTensorSquare_degreeTree62_580All
import Theorems.hex_db.hex_c2.Thm_OAI_UniversalTensorSquare_degreeTree62_583All
import Theorems.hex_4c.hex_26.Thm_OAI_UniversalTensorSquare_degreeTree62_586All
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8b.hex_2e.Thm_OAI_UniversalTensorSquare_sg17455
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508
import Theorems.hex_01.hex_0e.Thm_OAI_UniversalTensorSquare_sg38409

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes94
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 94. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg38453 : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,6,5,5,4,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20508 sg17455

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeTreeProof62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Tree Proof 62. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeTree62_587All : degreeTree62_587.All (RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg38453,degreeTree62_583All,degreeTree62_586All⟩

lemma degreeTree62_588All_oai : degreeTree62_588.All (RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg38409,degreeTree62_580All,degreeTree62_587All⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree62_588All_oai := @OAI.UniversalTensorSquare.degreeTree62_588All_oai
