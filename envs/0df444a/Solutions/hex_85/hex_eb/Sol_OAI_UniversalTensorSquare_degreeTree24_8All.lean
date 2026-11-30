-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree24_8All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:57:26.315856+00:00
-- url     : https://prove2.me/submissions/5d8ac13d-8c1e-4221-9667-c4a2146591ac

import Mathlib
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_0b.hex_7c.Def_OAIQ259US008
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_fc.hex_ad.Thm_OAI_UniversalTensorSquare_rowSquare_compact
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_72.hex_71.Thm_OAI_UniversalTensorSquare_sg11995
import Theorems.hex_be.hex_0e.Thm_OAI_UniversalTensorSquare_sg11997
import Theorems.hex_d0.hex_b7.Thm_OAI_UniversalTensorSquare_sg120
import Theorems.hex_93.hex_29.Thm_OAI_UniversalTensorSquare_sg12000
import Theorems.hex_84.hex_6a.Thm_OAI_UniversalTensorSquare_sg12001
import Theorems.hex_1f.hex_4f.Thm_OAI_UniversalTensorSquare_sg12002
import Theorems.hex_e2.hex_a9.Thm_OAI_UniversalTensorSquare_sg12003
import Theorems.hex_99.hex_a8.Thm_OAI_UniversalTensorSquare_sg12004
import Theorems.hex_18.hex_51.Thm_OAI_UniversalTensorSquare_sg12005
import Theorems.hex_6c.hex_76.Thm_OAI_UniversalTensorSquare_sg12006
import Theorems.hex_09.hex_db.Thm_OAI_UniversalTensorSquare_sg12007
import Theorems.hex_b6.hex_8a.Thm_OAI_UniversalTensorSquare_sg12008
import Theorems.hex_d4.hex_ca.Thm_OAI_UniversalTensorSquare_sg12010
import Theorems.hex_70.hex_83.Thm_OAI_UniversalTensorSquare_sg12011
import Theorems.hex_df.hex_b2.Thm_OAI_UniversalTensorSquare_sg12012
import Theorems.hex_5e.hex_e0.Thm_OAI_UniversalTensorSquare_sg12013
import Theorems.hex_6a.hex_ab.Thm_OAI_UniversalTensorSquare_sg12014
import Theorems.hex_80.hex_a1.Thm_OAI_UniversalTensorSquare_sg12015
import Theorems.hex_94.hex_98.Thm_OAI_UniversalTensorSquare_sg12017
import Theorems.hex_be.hex_97.Thm_OAI_UniversalTensorSquare_sg12018
import Theorems.hex_ad.hex_06.Thm_OAI_UniversalTensorSquare_sg12019
import Theorems.hex_45.hex_e4.Thm_OAI_UniversalTensorSquare_sg12020
import Theorems.hex_49.hex_19.Thm_OAI_UniversalTensorSquare_sg12021
import Theorems.hex_84.hex_20.Thm_OAI_UniversalTensorSquare_sg12023
import Theorems.hex_6c.hex_06.Thm_OAI_UniversalTensorSquare_sg12024
import Theorems.hex_1a.hex_31.Thm_OAI_UniversalTensorSquare_sg122
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_f4.hex_ff.Thm_OAI_UniversalTensorSquare_sg33
import Theorems.hex_10.hex_b0.Thm_OAI_UniversalTensorSquare_sg509
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586
import Theorems.hex_c1.hex_65.Thm_OAI_UniversalTensorSquare_sg768
import Theorems.hex_5c.hex_cc.Thm_OAI_UniversalTensorSquare_sg774
import Theorems.hex_a9.hex_07.Thm_OAI_UniversalTensorSquare_sg89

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

lemma sgCert17 : solveCompact 4 (.full [2,2]) (.full [2,1,1]) (.full [2,1,1])
    (certificateEdges [2,1,1] [2,1,1] [2,2] (Equiv.refl (Fin 4)) sgB17 sgT17) sgFlag17 = -2 := by
  decide +kernel

lemma sg17 : RowSquare [3,1] [2,2] := by
  apply rowSquare_compact (n := 4) (cs := [2,1,1]) (ts := [2,2])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl sgB17 sgT17 sgFlag17
  change solveCompact 4 (.full [2,2]) (.full [2,1,1]) (.full [2,1,1])
    (certificateEdges [2,1,1] [2,1,1] [2,2] (Equiv.refl (Fin 4)) sgB17 sgT17) sgFlag17 ≠ 0
  rw [sgCert17]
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

lemma sg9 : RowSquare [2,1,1] [2,1,1] := by
  exact rowSquare_short 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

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

lemma sg23 : RowSquare [2,1,1,1] [3,2] := by
  exact rowSquare_join (by decide) sg0 sg17

lemma sg152 : RowSquare [3,2,1,1] [5,2] := by
  exact rowSquare_join (by decide) sg1 sg23

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 1. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg773 : RowSquare [3,3,1,1,1,1] [4,3,3] := by
  exact rowSquare_join (by decide) sg9 sg89

lemma sg1203 : RowSquare [4,3,1,1,1,1] [3,2,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg9 sg178

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 3. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg2042 : RowSquare [4,3,1,1,1,1,1,1] [3,3,3,1,1,1,1] := by
  exact rowSquare_join (by decide) sg89 sg178

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes5
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 5. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg2576 : RowSquare [5,3,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg32 sg586

lemma sg2577 : RowSquare [5,3,1,1,1,1,1,1] [3,2,2,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg33 sg586

lemma sg2598 : RowSquare [5,4,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg152 sg122

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes8
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 8. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg4000 : RowSquare [5,5,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg120 sg509

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 14. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg6134 : RowSquare [5,4,2,2,2,2,1,1] [4,4,2,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg40 sg2598

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 16. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg7263 : RowSquare [5,5,2,2,2,2,1,1] [4,4,1,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg17 sg4000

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

lemma sg11996 : RowSquare [8,6,2,2,2,2,1,1] [6,5,5,2,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg773 sg2576

lemma sg11998 : RowSquare [8,6,2,2,2,2,1,1] [6,5,5,2,2,2,2] := by
  exact rowSquare_join (by decide) sg1203 sg2042

lemma sg11999 : RowSquare [8,6,2,2,2,2,1,1] [6,5,5,3,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg768 sg2577

lemma sg12009 : RowSquare [8,6,2,2,2,2,1,1] [6,6,1,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg17 sg7263

lemma sg12016 : RowSquare [8,6,2,2,2,2,1,1] [6,6,3,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg40 sg6134

lemma sg12022 : RowSquare [8,6,2,2,2,2,1,1] [6,6,3,3,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg774 sg2576

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeTreeProof24
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Tree Proof 24. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeTree24_8All_oai : degreeTree24_8.All (RowSquare [8,6,2,2,2,2,1,1]) := by
  exact ⟨sg12010,⟨sg12002,⟨sg11998,⟨sg11996,⟨sg11995,True.intro,True.intro⟩,⟨sg11997,True.intro,True.intro⟩⟩,⟨sg12000,⟨sg11999,True.intro,True.intro⟩,⟨sg12001,True.intro,True.intro⟩⟩⟩,⟨sg12006,⟨sg12004,⟨sg12003,True.intro,True.intro⟩,⟨sg12005,True.intro,True.intro⟩⟩,⟨sg12008,⟨sg12007,True.intro,True.intro⟩,⟨sg12009,True.intro,True.intro⟩⟩⟩⟩,⟨sg12018,⟨sg12014,⟨sg12012,⟨sg12011,True.intro,True.intro⟩,⟨sg12013,True.intro,True.intro⟩⟩,⟨sg12016,⟨sg12015,True.intro,True.intro⟩,⟨sg12017,True.intro,True.intro⟩⟩⟩,⟨sg12022,⟨sg12020,⟨sg12019,True.intro,True.intro⟩,⟨sg12021,True.intro,True.intro⟩⟩,⟨sg12024,⟨sg12023,True.intro,True.intro⟩,True.intro⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree24_8All_oai := @OAI.UniversalTensorSquare.degreeTree24_8All_oai
