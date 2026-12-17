-- Prove2me | solution 1 for GlobalTheory.T.rankMu_all_linked_members
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:03:55.506505+00:00
-- url     : https://prove2.me/submissions/bf737bdc-5d53-4213-be3c-93099e866091

import Definitions.hex_f1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RankConditionAllMembersStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_a3.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CoreAltAltBis
import Definitions.hex_01.hex_11.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ColumnChoiceWithTies
import Definitions.hex_29.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TwistedBundle
import Definitions.hex_69.hex_81.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RankMuOfBundle
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_4d.hex_23.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RankMuOfBundleStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_94.hex_9c.Thm_GlobalTheory_Fam_MemberCount_rankMu_of_good_linked


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (hL : _root_.UpperTheory.Zero.LLC.RecTExists) (p : _root_.GlobalTheory.Mem.Top.Bl.Parameters hL), GlobalTheory.Fc.RowE (Bl.IsGoodE p.s) (_root_.GlobalTheory.Mem.Top.Bl.BundleLinkage p) (fun _ D _ _ _ => ∀ u, GlobalTheory.Core.Rk.RankMu D u) := by
  first | exact @_root_.GlobalTheory.Fam.MemberCount.rankMu_of_good_linked | exact _root_.GlobalTheory.Fam.MemberCount.rankMu_of_good_linked | (intros; apply _root_.GlobalTheory.Fam.MemberCount.rankMu_of_good_linked <;> assumption)
end _root_.GlobalTheory.T
