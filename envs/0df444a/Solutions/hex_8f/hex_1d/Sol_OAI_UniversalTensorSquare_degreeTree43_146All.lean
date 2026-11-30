-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_146All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-16T08:05:28.783202+00:00
-- url     : https://prove2.me/submissions/393928ed-8d7e-4145-9cbe-d34620a4acd2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6b.hex_e1.Thm_OAI_UniversalTensorSquare_sg10260
import Theorems.hex_a0.hex_40.Thm_OAI_UniversalTensorSquare_sg25548
import Theorems.hex_d1.hex_40.Thm_OAI_UniversalTensorSquare_sg25549
import Theorems.hex_e4.hex_b6.Thm_OAI_UniversalTensorSquare_sg25550
import Theorems.hex_1b.hex_4f.Thm_OAI_UniversalTensorSquare_sg25551
import Theorems.hex_58.hex_5d.Thm_OAI_UniversalTensorSquare_sg25552
import Theorems.hex_03.hex_60.Thm_OAI_UniversalTensorSquare_sg25553
import Theorems.hex_1b.hex_52.Thm_OAI_UniversalTensorSquare_sg25554
import Theorems.hex_48.hex_fb.Thm_OAI_UniversalTensorSquare_sg25555
import Theorems.hex_ac.hex_27.Thm_OAI_UniversalTensorSquare_sg25556
import Theorems.hex_78.hex_a6.Thm_OAI_UniversalTensorSquare_sg25557
import Theorems.hex_ed.hex_d3.Thm_OAI_UniversalTensorSquare_sg25558
import Theorems.hex_04.hex_1e.Thm_OAI_UniversalTensorSquare_sg25559
import Theorems.hex_b3.hex_76.Thm_OAI_UniversalTensorSquare_sg25560
import Theorems.hex_2b.hex_ca.Thm_OAI_UniversalTensorSquare_sg25561
import Theorems.hex_53.hex_5f.Thm_OAI_UniversalTensorSquare_sg25562
import Theorems.hex_d1.hex_ad.Thm_OAI_UniversalTensorSquare_sg25563
import Theorems.hex_87.hex_7c.Thm_OAI_UniversalTensorSquare_sg25564
import Theorems.hex_50.hex_55.Thm_OAI_UniversalTensorSquare_sg25565
import Theorems.hex_dc.hex_eb.Thm_OAI_UniversalTensorSquare_sg25566
import Theorems.hex_fc.hex_f4.Thm_OAI_UniversalTensorSquare_sg25567
import Theorems.hex_56.hex_48.Thm_OAI_UniversalTensorSquare_sg25568
import Theorems.hex_c7.hex_63.Thm_OAI_UniversalTensorSquare_sg25569
import Theorems.hex_2c.hex_6b.Thm_OAI_UniversalTensorSquare_sg25570
import Theorems.hex_d9.hex_fa.Thm_OAI_UniversalTensorSquare_sg25571
import Theorems.hex_2c.hex_50.Thm_OAI_UniversalTensorSquare_sg25572
import Theorems.hex_92.hex_0e.Thm_OAI_UniversalTensorSquare_sg25573
import Theorems.hex_01.hex_ee.Thm_OAI_UniversalTensorSquare_sg25574
import Theorems.hex_42.hex_c0.Thm_OAI_UniversalTensorSquare_sg25576
import Theorems.hex_19.hex_3f.Thm_OAI_UniversalTensorSquare_sg25577
import Theorems.hex_02.hex_34.Thm_OAI_UniversalTensorSquare_sg25578
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 62. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg25575 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,5,5,4,3,3,1,1] := by
  exact rowSquare_join (by decide) sg8425 sg10260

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

lemma degreeTree43_146All_oai : degreeTree43_146.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg25563,⟨sg25555,⟨sg25551,⟨sg25549,⟨sg25548,True.intro,True.intro⟩,⟨sg25550,True.intro,True.intro⟩⟩,⟨sg25553,⟨sg25552,True.intro,True.intro⟩,⟨sg25554,True.intro,True.intro⟩⟩⟩,⟨sg25559,⟨sg25557,⟨sg25556,True.intro,True.intro⟩,⟨sg25558,True.intro,True.intro⟩⟩,⟨sg25561,⟨sg25560,True.intro,True.intro⟩,⟨sg25562,True.intro,True.intro⟩⟩⟩⟩,⟨sg25571,⟨sg25567,⟨sg25565,⟨sg25564,True.intro,True.intro⟩,⟨sg25566,True.intro,True.intro⟩⟩,⟨sg25569,⟨sg25568,True.intro,True.intro⟩,⟨sg25570,True.intro,True.intro⟩⟩⟩,⟨sg25575,⟨sg25573,⟨sg25572,True.intro,True.intro⟩,⟨sg25574,True.intro,True.intro⟩⟩,⟨sg25577,⟨sg25576,True.intro,True.intro⟩,⟨sg25578,True.intro,True.intro⟩⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_146All_oai := @OAI.UniversalTensorSquare.degreeTree43_146All_oai
