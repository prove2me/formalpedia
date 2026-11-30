-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg34
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T09:31:25.232678+00:00
-- url     : https://prove2.me/submissions/344ce126-8a09-46d5-b76a-736a4ee89bf1

import Mathlib
import Definitions.hex_e1.hex_05.Def_UniversalTensorSquares
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Theorems.hex_de.hex_17.Thm_OAI_Saxl_Columns_polytabloid_placed_expansion
import Theorems.hex_13.hex_92.Thm_OAI_Saxl_intertwiningLiftSubrep_injective
import Theorems.hex_62.hex_5c.Thm_OAI_Saxl_kronecker_pos_of_contraction
import Theorems.hex_96.hex_7b.Thm_OAI_Saxl_orbitAverage_base
import Theorems.hex_31.hex_d6.Thm_OAI_Saxl_specht_sign_transpose_uts
import Theorems.hex_f1.hex_01.Thm_OAI_UniversalTensorSquare_certificate5
import Theorems.hex_08.hex_fa.Thm_OAI_UniversalTensorSquare_eq_diagramOfCols
import Theorems.hex_90.hex_34.Thm_OAI_UniversalTensorSquare_fiveWitness_self
import Theorems.hex_f4.hex_ca.Thm_OAI_UniversalTensorSquare_five_kronecker_pos
import Theorems.hex_a4.hex_bb.Thm_OAI_UniversalTensorSquare_five_positive311
import Theorems.hex_30.hex_e6.Thm_OAI_UniversalTensorSquare_five_positive32
import Theorems.hex_84.hex_8d.Thm_OAI_UniversalTensorSquare_five_positive41
import Theorems.hex_94.hex_8f.Thm_OAI_UniversalTensorSquare_five_positive5
import Theorems.hex_51.hex_95.Thm_OAI_UniversalTensorSquare_five_positive_certificate
import Theorems.hex_f9.hex_13.Thm_OAI_UniversalTensorSquare_five_positive_target_eq
import Theorems.hex_2c.hex_a0.Thm_OAI_UniversalTensorSquare_kronecker_pos_transpose
import Theorems.hex_bc.hex_fe.Thm_OAI_UniversalTensorSquare_partitionLists_five
import Theorems.hex_7f.hex_6b.Thm_OAI_UniversalTensorSquare_rowDiagram_eq
import Theorems.hex_a8.hex_16.Thm_OAI_UniversalTensorSquare_rowLens_mem_partitionLists

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupLocalLeaves
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Local Leaves. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg34_oai : RowSquare [3,1,1] [2,2,1] := by
  have he : rowDiagram [3,1,1] = fiveWitness := by
    rw [rowDiagram_eq _ (by decide)]
    apply YoungDiagram.ext
    decide
  change SquareOccurs (rowDiagram [3,1,1]) (rowDiagram [2,2,1])
  have hh : SquareOccurs fiveWitness (rowDiagram [2,2,1]) :=
    ⟨5,canonicalTableau _ fiveWitness_card,canonicalTableau _ (rowDiagram_card [2,2,1]),
      five_kronecker_pos _ (rowDiagram_card [2,2,1])⟩
  exact Eq.mpr (congrArg (fun α => SquareOccurs α (rowDiagram [2,2,1])) he) hh

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg34_oai := @OAI.UniversalTensorSquare.sg34_oai
