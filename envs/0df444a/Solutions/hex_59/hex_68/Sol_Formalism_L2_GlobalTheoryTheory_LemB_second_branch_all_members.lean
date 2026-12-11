-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.second_branch_all_members
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T20:57:59.453625+00:00
-- url     : https://prove2.me/submissions/b24ea502-6003-40f7-bbe4-74dccfbe5b97

import Definitions.hex_a3.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfRationality
import Definitions.hex_71.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_RatStab
import Definitions.hex_5b.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchAllMembers
import Theorems.hex_b9.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_LemB_ratGL_holds
import Theorems.hex_0c.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_LemB_ratInC_holds
import Theorems.hex_89.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_LemB_second_branch_of_rationality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (u : D.what₂.Word), Formalism.MainNotions.RT.SecondBranchIntegralityUnderForms D u :=
  second_branch_of_rationality ratInC_holds ratGL_holds
end Formalism.L2.GlobalTheoryTheory.LemB
