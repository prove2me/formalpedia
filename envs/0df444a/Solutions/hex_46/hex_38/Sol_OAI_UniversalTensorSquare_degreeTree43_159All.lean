-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_159All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-16T08:29:54.064971+00:00
-- url     : https://prove2.me/submissions/f5248e56-34e8-4f9e-8762-226026ca31ff

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Theorems.hex_45.hex_5a.Thm_OAI_UniversalTensorSquare_degreeTree43_149All
import Theorems.hex_bc.hex_a2.Thm_OAI_UniversalTensorSquare_degreeTree43_154All
import Theorems.hex_f8.hex_56.Thm_OAI_UniversalTensorSquare_degreeTree43_157All
import Theorems.hex_e2.hex_ff.Thm_OAI_UniversalTensorSquare_sg25611
import Theorems.hex_ff.hex_c0.Thm_OAI_UniversalTensorSquare_sg25676

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeTreeProof43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Tree Proof 43. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeTree43_158All : degreeTree43_158.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg25676,degreeTree43_154All,degreeTree43_157All⟩

lemma degreeTree43_159All_oai : degreeTree43_159.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg25611,degreeTree43_149All,degreeTree43_158All⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_159All_oai := @OAI.UniversalTensorSquare.degreeTree43_159All_oai
