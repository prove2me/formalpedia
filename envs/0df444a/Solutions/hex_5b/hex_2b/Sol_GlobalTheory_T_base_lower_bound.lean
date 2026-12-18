-- Prove2me | solution 1 for GlobalTheory.T.base_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:44:14.348924+00:00
-- url     : https://prove2.me/submissions/db3336a2-8a0d-46e5-980a-ea38d95eafdd

import Mathlib
import Definitions.hex_84.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLowerBound
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_70.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLowerBoundStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_c6.hex_6b.Thm_GlobalTheory_BigOn_Exp_baseGe_of
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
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
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.RayClassFieldSt → GlobalTheory.SerStd.SeriesRatS → BaseGe := by
  first | exact @GlobalTheory.BigOn.Exp.baseGe_of | exact GlobalTheory.BigOn.Exp.baseGe_of | (intros; apply GlobalTheory.BigOn.Exp.baseGe_of <;> assumption)
end _root_.GlobalTheory.T
