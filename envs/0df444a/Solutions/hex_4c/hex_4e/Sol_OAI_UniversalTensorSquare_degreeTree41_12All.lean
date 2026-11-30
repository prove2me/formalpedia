-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree41_12All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:53:42.919889+00:00
-- url     : https://prove2.me/submissions/3f765631-e735-401f-adb4-eb115325d78c

import Mathlib
import Definitions.hex_e1.hex_05.Def_UniversalTensorSquares
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Theorems.hex_e4.hex_97.Thm_OAI_UniversalTensorSquare_degreeTree41_11All
import Theorems.hex_7f.hex_6b.Thm_OAI_UniversalTensorSquare_rowDiagram_eq
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0c.hex_7d.Thm_OAI_UniversalTensorSquare_seven_kronecker_pos
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_72.hex_e8.Thm_OAI_UniversalTensorSquare_sg1032
import Theorems.hex_a1.hex_1c.Thm_OAI_UniversalTensorSquare_sg1036
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754
import Theorems.hex_f3.hex_5b.Thm_OAI_UniversalTensorSquare_sg23639
import Theorems.hex_07.hex_d6.Thm_OAI_UniversalTensorSquare_sg23640
import Theorems.hex_d9.hex_3b.Thm_OAI_UniversalTensorSquare_sg23641
import Theorems.hex_06.hex_16.Thm_OAI_UniversalTensorSquare_sg23642
import Theorems.hex_33.hex_a8.Thm_OAI_UniversalTensorSquare_sg23643
import Theorems.hex_44.hex_b4.Thm_OAI_UniversalTensorSquare_sg23644
import Theorems.hex_a6.hex_47.Thm_OAI_UniversalTensorSquare_sg23645
import Theorems.hex_91.hex_1d.Thm_OAI_UniversalTensorSquare_sg23646
import Theorems.hex_16.hex_7f.Thm_OAI_UniversalTensorSquare_sg23648
import Theorems.hex_fa.hex_a9.Thm_OAI_UniversalTensorSquare_sg23649
import Theorems.hex_e1.hex_c6.Thm_OAI_UniversalTensorSquare_sg23650
import Theorems.hex_1c.hex_f4.Thm_OAI_UniversalTensorSquare_sg23651
import Theorems.hex_e3.hex_db.Thm_OAI_UniversalTensorSquare_sg23654
import Theorems.hex_24.hex_1c.Thm_OAI_UniversalTensorSquare_sg23655
import Theorems.hex_a8.hex_97.Thm_OAI_UniversalTensorSquare_sg2596
import Theorems.hex_f4.hex_ff.Thm_OAI_UniversalTensorSquare_sg33
import Theorems.hex_53.hex_06.Thm_OAI_UniversalTensorSquare_sg373
import Theorems.hex_58.hex_98.Thm_OAI_UniversalTensorSquare_sg4160
import Theorems.hex_65.hex_08.Thm_OAI_UniversalTensorSquare_sg49
import Theorems.hex_aa.hex_b0.Thm_OAI_UniversalTensorSquare_sg615
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7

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

lemma sg179 : RowSquare [4,1,1,1] [2,1,1,1,1,1] := by
  have he : rowDiagram [4,1,1,1] = sevenWitness := by
    rw [rowDiagram_eq _ (by decide)]
    apply YoungDiagram.ext
    decide
  change SquareOccurs (rowDiagram [4,1,1,1]) (rowDiagram [2,1,1,1,1,1])
  have hh : SquareOccurs sevenWitness (rowDiagram [2,1,1,1,1,1]) :=
    ⟨7,canonicalTableau _ sevenWitness_card,canonicalTableau _ (rowDiagram_card [2,1,1,1,1,1]),
      seven_kronecker_pos _ (rowDiagram_card [2,1,1,1,1,1])⟩
  exact Eq.mpr (congrArg (fun α => SquareOccurs α (rowDiagram [2,1,1,1,1,1])) he) hh

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 0. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg263 : RowSquare [3,1,1,1,1,1] [5,1,1,1] := by
  exact rowSquare_join (by decide) sg7 sg33

lemma sg316 : RowSquare [4,1,1,1,1] [3,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg0 sg179

lemma sg676 : RowSquare [6,1,1,1] [3,2,2,2] := by
  exact rowSquare_join (by decide) sg0 sg373

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes11
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 11. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg5208 : RowSquare [4,4,2,1,1,1,1,1,1,1,1] [4,4,4,4,1,1] := by
  exact rowSquare_join (by decide) sg373 sg1032

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 10. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg4652 : RowSquare [4,4,1,1,1,1,1,1,1,1,1] [5,4,4,4] := by
  exact rowSquare_join (by decide) sg373 sg676

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 18. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg7790 : RowSquare [6,5,2,1,1,1,1,1,1,1] [4,2,2,2,2,2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg316 sg1754

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 13. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg5910 : RowSquare [4,4,2,2,1,1,1,1,1,1,1] [5,4,4,2,2,2] := by
  exact rowSquare_join (by decide) sg615 sg1036

lemma sg6124 : RowSquare [5,4,2,2,1,1,1,1,1,1] [6,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg49 sg2596

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 19. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg8276 : RowSquare [5,5,2,2,1,1,1,1,1,1,1] [7,4,4,2,2,2] := by
  exact rowSquare_join (by decide) sg1 sg5910

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes25
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 25. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg10575 : RowSquare [6,6,2,1,1,1,1,1,1,1,1] [5,5,5,5,1,1] := by
  exact rowSquare_join (by decide) sg13 sg5208

end UniversalTensorSquare
end
end

end OAI
end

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

lemma sg11786 : RowSquare [7,6,3,2,1,1,1,1,1,1] [6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg263 sg4160

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes57
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 57. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg23647 : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [11,6,6,4,4,4,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg7790 sg8276

lemma sg23652 : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [11,6,6,6,1,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg4652 sg11786

lemma sg23653 : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [11,6,6,6,2,2,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg6124 sg10575

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeTreeProof41
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Tree Proof 41. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeTree41_10All : degreeTree41_10.All (RowSquare [11,10,4,3,2,2,2,2,2,2,1]) := by
  exact ⟨sg23647,⟨sg23643,⟨sg23641,⟨sg23640,⟨sg23639,True.intro,True.intro⟩,True.intro⟩,⟨sg23642,True.intro,True.intro⟩⟩,⟨sg23645,⟨sg23644,True.intro,True.intro⟩,⟨sg23646,True.intro,True.intro⟩⟩⟩,⟨sg23651,⟨sg23649,⟨sg23648,True.intro,True.intro⟩,⟨sg23650,True.intro,True.intro⟩⟩,⟨sg23653,⟨sg23652,True.intro,True.intro⟩,⟨sg23654,True.intro,True.intro⟩⟩⟩⟩

lemma degreeTree41_12All_oai : degreeTree41_12.All (RowSquare [11,10,4,3,2,2,2,2,2,2,1]) := by
  exact ⟨sg23655,degreeTree41_10All,degreeTree41_11All⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree41_12All_oai := @OAI.UniversalTensorSquare.degreeTree41_12All_oai
