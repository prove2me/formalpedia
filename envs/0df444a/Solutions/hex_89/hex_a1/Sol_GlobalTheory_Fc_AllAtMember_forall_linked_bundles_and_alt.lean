-- Prove2me | solution 1 for GlobalTheory.Fc.AllAtMember.forall_linked_bundles_and_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:37:51.296316+00:00
-- url     : https://prove2.me/submissions/7ef5b208-7c39-4d02-aa2b-5e5952f0234e

import Definitions.hex_78.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConstructedAfterLargeBaseCorePropertyOfForall
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_01.hex_11.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ColumnChoiceWithTies
import Definitions.hex_af.hex_ef.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ForallLinkedBundlesAndAlt
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_22.hex_0f.Thm_Formalism_MainNotions_DIV_Ev_and
import Theorems.hex_3a.hex_6b.Thm_Formalism_MainNotions_FamU_and
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_22.hex_68.Thm_Formalism_MainNotions_Pk_EvL_and
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_3a.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_TransportedAlt_and
import Theorems.hex_1a.hex_98.Thm_GlobalTheory_BigTop_EvPt_and
import Theorems.hex_e4.hex_1d.Thm_GlobalTheory_BigTop_EventuallyAtPoints_and
import Theorems.hex_67.hex_ea.Thm_GlobalTheory_BigTop_Fun_Lf_and
import Theorems.hex_05.hex_3d.Thm_GlobalTheory_BlockComplement_AE_and
import Theorems.hex_87.hex_fe.Thm_GlobalTheory_CovTop_EvTied_and
import Theorems.hex_f8.hex_ce.Thm_GlobalTheory_EX_SzRow_and
import Theorems.hex_8b.hex_bf.Thm_GlobalTheory_Fc_EvP_and
import Theorems.hex_39.hex_ea.Thm_GlobalTheory_Fc_LargeBaseCondition_and
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_Fc_ParEv_and
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_Fc_RowE_and
import Theorems.hex_4c.hex_91.Thm_GlobalTheory_Fc_RowL_and
import Theorems.hex_00.hex_83.Thm_GlobalTheory_Fc_Row_and
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_02.hex_30.Thm_GlobalTheory_Mem_Top_Bl_StepW_and
import Theorems.hex_3f.hex_53.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_and
import Theorems.hex_15.hex_0c.Thm_PI_WBL_Eventually_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.AllAtMember
variable {KP : ∀ B : GlobalTheory.Mem.Base, Fr B.toPre → Prop} {Q Q' : V4.Slot}
namespace GlobalTheory.Fc.AllAtMember
theorem _root_.solution {Lk : LkT _root_.GlobalTheory.Fc.BundleCondition} {H H' : ∀ 𝒜 : FamClass, RawSel _root_.GlobalTheory.Fc.BundleCondition 𝒜 → Prop}
    (h : Lg1 KP Q Q' fun S => Row S Lk H) (h' : Lg1 KP Q Q' fun S => Row S Lk H') :
    Lg1 KP Q Q' fun S => Row S Lk fun 𝒜 σ => H 𝒜 σ ∧ H' 𝒜 σ :=
  RowL.and (KP := KP) (Q := Q) (Q' := Q') h h'
end GlobalTheory.Fc.AllAtMember
