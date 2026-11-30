-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.stmtE_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:48:55.237314+00:00
-- url     : https://prove2.me/submissions/1a55afec-727d-4d79-81ff-c13adc0a918f

import Definitions.hex_ba.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_StatementsOfRemainingBound
import Definitions.hex_2b.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_RemainingPrimesOfAdmitted
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_f4.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers
import Theorems.hex_83.hex_13.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_restComp_proved
import Theorems.hex_6f.hex_c8.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_restSz_proved
import Theorems.hex_08.hex_c0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_stmtE_of_rest
import Theorems.hex_c3.hex_25.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_stmtE_of_rest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (c : LatCmp D) (Dx : DivX D) :
    ClosedFormOfAdmitted D L X Y K c Dx := stmtE_of_rest restComp_proved (by norm_num) restSz_proved D L X Y K c Dx
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
