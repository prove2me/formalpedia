-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.stmt_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:16:56.690819+00:00
-- url     : https://prove2.me/submissions/71c48d48-324e-4876-be33-d1f8e20f4eb5

import Definitions.hex_ba.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_StatementsOfRemainingBound
import Definitions.hex_2b.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_RemainingPrimesOfAdmitted
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_f4.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers
import Theorems.hex_83.hex_13.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_restComp_proved
import Theorems.hex_a9.hex_d4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_stmt_of_rest
import Theorems.hex_fa.hex_2a.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_stmt_of_rest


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
    Stmt D L X Y K c Dx := stmt_of_rest restComp_proved D L X Y K c Dx
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
