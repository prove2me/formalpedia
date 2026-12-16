-- Prove2me | solution 1 for P2M_GlobalTheory_T_twAdm__1ed29cd5b7e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:29:30.089083+00:00
-- url     : https://prove2.me/submissions/8e9d16dc-84cb-4371-9f7b-f4c781e7c6e5

import Mathlib
import Definitions.hex_38.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAtComp
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_93.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAtCompStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_81.hex_67.Thm_GlobalTheory_BigOn_Exp_twAdm
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : TwAdm := by
  first | exact @GlobalTheory.BigOn.Exp.twAdm | exact GlobalTheory.BigOn.Exp.twAdm | (intros; apply GlobalTheory.BigOn.Exp.twAdm <;> assumption)
end _root_.GlobalTheory.T
