-- Prove2me | solution 1 for GlobalTheory.T.conclF_of_family_facts_and_bound_at_two_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:52:19.509484+00:00
-- url     : https://prove2.me/submissions/3988bfce-070c-4553-ae4c-2907e74e0f64

import Definitions.hex_4f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConclusionOfFamilyFactsStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_9f.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BoundAtTwoThreeFamilyFon
import Definitions.hex_ed.hex_07.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsFurtherTail
import Definitions.hex_f1.hex_c4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsFurtherTailStatement
import Theorems.hex_98.hex_c0.Thm_GlobalTheory_AdmGThreeRest_main_alt_alt
import Theorems.hex_33.hex_a7.Thm_GlobalTheory_AdmGTwoLarge_main_alt_alt
import Theorems.hex_22.hex_68.Thm_GlobalTheory_AdmissibleSetting_main_alt_alt
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_BridgeAdmDict_main_alt_alt
import Theorems.hex_a8.hex_3c.Thm_GlobalTheory_CrysChiOne_main_alt_alt
import Theorems.hex_db.hex_e8.Thm_GlobalTheory_CrysFromGTwo_main_alt_alt
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_1a.hex_08.Thm_GlobalTheory_DualTwistCrys_main_alt_alt
import Theorems.hex_82.hex_98.Thm_GlobalTheory_GTwoTheta_main_alt_alt
import Theorems.hex_ce.hex_fa.Thm_GlobalTheory_HostJumpWin_main_alt_alt
import Theorems.hex_4e.hex_98.Thm_GlobalTheory_HubFon_main_alt_alt
import Theorems.hex_97.hex_cf.Thm_GlobalTheory_HubX_Assembly_main_alt_alt
import Theorems.hex_2b.hex_0b.Thm_GlobalTheory_JumpShapeAt_main_alt_alt
import Theorems.hex_45.hex_f6.Thm_GlobalTheory_LiftExpSplit_main_alt_alt
import Theorems.hex_4e.hex_8e.Thm_GlobalTheory_NLinkClose_main_alt_alt
import Theorems.hex_22.hex_61.Thm_GlobalTheory_NLinkE_main_alt_alt
import Theorems.hex_7f.hex_c0.Thm_GlobalTheory_NLinkTameShape_main_alt_alt
import Theorems.hex_fd.hex_69.Thm_GlobalTheory_NLinkTyp_main_alt_alt
import Theorems.hex_2d.hex_6a.Thm_GlobalTheory_NLink_AmbSub_main_alt_alt
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_NLink_InertStep_main_alt_alt
import Theorems.hex_08.hex_6c.Thm_GlobalTheory_NLink_PowerSmulVanishing_main_alt_alt
import Theorems.hex_cb.hex_2c.Thm_GlobalTheory_NSizes_main_alt_alt
import Theorems.hex_a0.hex_55.Thm_GlobalTheory_QuadAtQ_main_alt_alt
import Theorems.hex_75.hex_c7.Thm_GlobalTheory_SetPtOff_main_alt_alt
import Theorems.hex_1e.hex_45.Thm_GlobalTheory_TheoremBQD_main_alt_alt
import Theorems.hex_9d.hex_23.Thm_GlobalTheory_TheoremFiveAtS_main_alt_alt
import Theorems.hex_33.hex_3b.Thm_GlobalTheory_UnrNoChi_main_alt_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses₂ → ∀ {eps : ℝ} (Fm : FamP eps), ∀ (C : ℝ) (CT : ℕ), 0 ≤ C → TwGood Fm → _root_.GlobalTheory.NLink.FactsFAlt Fm C CT → _root_.GlobalTheory.NLink.BoundAtTwoThreeFamilyFonAlt Fm → ConclF Fm := by
  first | exact @_root_.GlobalTheory.NLinkClose.main_alt_alt | exact _root_.GlobalTheory.NLinkClose.main_alt_alt | (intros; apply _root_.GlobalTheory.NLinkClose.main_alt_alt <;> assumption)
end _root_.GlobalTheory.T
