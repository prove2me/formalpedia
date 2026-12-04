-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Ext_CutA_beConj_of__b2ab881f11ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:00:50.572488+00:00
-- url     : https://prove2.me/submissions/8dcf7a48-7ecb-4703-b853-a14edfdad697

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_e4.hex_5b.Thm_Formalism_MainNotions_Ext_CutA_okpNorm_holds
import Theorems.hex_05.hex_c3.Thm_Formalism_MainNotions_Ext_CutA_okpTwoUnits_holds
import Theorems.hex_f3.hex_c1.Thm_Formalism_MainNotions_Ext_CutA_beConj_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext NumberField
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution (H : BeConjOfNorm) (D : D7) (he : endInt D) (ha : addInt D) (hn : phNorm D) (hB : beBiadd D) :
    beConj D :=
  beConj_of H D (okpNorm_holds D) (okpTwoUnits_holds D) he ha hn hB
end Formalism.MainNotions.Ext.CutA
