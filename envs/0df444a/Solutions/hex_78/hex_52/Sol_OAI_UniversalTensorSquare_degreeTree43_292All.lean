-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_292All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:43:13.786138+00:00
-- url     : https://prove2.me/submissions/bfd354ad-2aa3-40ba-9b9c-1b47861323be

import Mathlib
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_fc.hex_ad.Thm_OAI_UniversalTensorSquare_rowSquare_compact
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_d4.hex_25.Thm_OAI_UniversalTensorSquare_sg10318
import Theorems.hex_a3.hex_75.Thm_OAI_UniversalTensorSquare_sg10410
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754
import Theorems.hex_32.hex_78.Thm_OAI_UniversalTensorSquare_sg20
import Theorems.hex_35.hex_48.Thm_OAI_UniversalTensorSquare_sg2251
import Theorems.hex_3a.hex_e4.Thm_OAI_UniversalTensorSquare_sg271
import Theorems.hex_1d.hex_16.Thm_OAI_UniversalTensorSquare_sg27420
import Theorems.hex_90.hex_d6.Thm_OAI_UniversalTensorSquare_sg27422
import Theorems.hex_ef.hex_0f.Thm_OAI_UniversalTensorSquare_sg27423
import Theorems.hex_43.hex_84.Thm_OAI_UniversalTensorSquare_sg27424
import Theorems.hex_8b.hex_d8.Thm_OAI_UniversalTensorSquare_sg27426
import Theorems.hex_f9.hex_cd.Thm_OAI_UniversalTensorSquare_sg27428
import Theorems.hex_fa.hex_53.Thm_OAI_UniversalTensorSquare_sg27429
import Theorems.hex_7c.hex_67.Thm_OAI_UniversalTensorSquare_sg27430
import Theorems.hex_ee.hex_c1.Thm_OAI_UniversalTensorSquare_sg27431
import Theorems.hex_70.hex_67.Thm_OAI_UniversalTensorSquare_sg27432
import Theorems.hex_d8.hex_b2.Thm_OAI_UniversalTensorSquare_sg535
import Theorems.hex_11.hex_47.Thm_OAI_UniversalTensorSquare_sg537
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7
import Theorems.hex_95.hex_56.Thm_OAI_UniversalTensorSquare_sg809
import Theorems.hex_16.hex_06.Thm_OAI_UniversalTensorSquare_sg8415
import Theorems.hex_a9.hex_b5.Thm_OAI_UniversalTensorSquare_sg8423
import Theorems.hex_d9.hex_9a.Thm_OAI_UniversalTensorSquare_sg9300
import Theorems.hex_9a.hex_4d.Thm_OAI_UniversalTensorSquare_sg9850
import Theorems.hex_9f.hex_ae.Thm_OAI_UniversalTensorSquare_sg9860

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupLeaves1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Leaves 1. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sgCert67 : solveCompact 6 (.full [4,2]) (.full [3,1,1,1]) (.full [3,1,1,1])
    (certificateEdges [3,1,1,1] [3,1,1,1] [4,2] (Equiv.refl (Fin 6)) sgB67 sgT67) sgFlag67 = -8 := by
  decide +kernel

lemma sg67 : RowSquare [3,1,1,1] [2,2,1,1] := by
  apply rowSquare_compact (n := 6) (cs := [3,1,1,1]) (ts := [4,2])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl sgB67 sgT67 sgFlag67
  change solveCompact 6 (.full [4,2]) (.full [3,1,1,1]) (.full [3,1,1,1])
    (certificateEdges [3,1,1,1] [3,1,1,1] [4,2] (Equiv.refl (Fin 6)) sgB67 sgT67) sgFlag67 ≠ 0
  rw [sgCert67]
  norm_num

end UniversalTensorSquare
end
end

end OAI
end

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

lemma sg40 : RowSquare [3,2] [2,2,1] := by
  exact rowSquare_short 2 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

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

lemma sg111 : RowSquare [2,1,1,1,1,1] [5,2] := by
  exact rowSquare_join (by decide) sg7 sg17

end UniversalTensorSquare
end
end

end OAI
end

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

lemma sg1329 : RowSquare [6,1,1,1,1,1] [2,2,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20 sg111

lemma sg1436 : RowSquare [6,3,1,1] [4,4,2,1] := by
  exact rowSquare_join (by decide) sg40 sg67

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 20. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg8649 : RowSquare [6,5,2,2,1,1,1,1,1,1] [3,3,2,2,2,2,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg535 sg1754

lemma sg8652 : RowSquare [6,5,2,2,1,1,1,1,1,1] [3,3,3,3,2,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg537 sg1754

lemma sg8722 : RowSquare [6,6,2,1,1,1,1,1,1,1] [3,3,3,3,3,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg809 sg1327

lemma sg8793 : RowSquare [7,5,2,1,1,1,1,1,1,1] [3,3,3,3,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg271 sg2251

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes22
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 22. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg9586 : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,6,3,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg1329 sg1436

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes67
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 67. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg27419 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,5,3,2,2,2,2,2,1] := by
  exact rowSquare_join (by decide) sg8415 sg10410

lemma sg27421 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,5,3,3,2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg8793 sg9300

lemma sg27425 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,5,3,3,3,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg8649 sg9860

lemma sg27427 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,5,3,3,3,2,2,1] := by
  exact rowSquare_join (by decide) sg8423 sg10318

lemma sg27433 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,5,4,2,2,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg8652 sg9850

lemma sg27434 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,5,4,2,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg8722 sg9586

end UniversalTensorSquare
end
end

end OAI
end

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

lemma degreeTree43_292All_oai : degreeTree43_292.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg27427,⟨sg27423,⟨sg27421,⟨sg27420,⟨sg27419,True.intro,True.intro⟩,True.intro⟩,⟨sg27422,True.intro,True.intro⟩⟩,⟨sg27425,⟨sg27424,True.intro,True.intro⟩,⟨sg27426,True.intro,True.intro⟩⟩⟩,⟨sg27431,⟨sg27429,⟨sg27428,True.intro,True.intro⟩,⟨sg27430,True.intro,True.intro⟩⟩,⟨sg27433,⟨sg27432,True.intro,True.intro⟩,⟨sg27434,True.intro,True.intro⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_292All_oai := @OAI.UniversalTensorSquare.degreeTree43_292All_oai
