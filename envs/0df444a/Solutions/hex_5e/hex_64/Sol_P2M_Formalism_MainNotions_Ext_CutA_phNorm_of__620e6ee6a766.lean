-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Ext_CutA_phNorm_of__620e6ee6a766
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:50:44.226566+00:00
-- url     : https://prove2.me/submissions/1e09fc8d-9520-492e-a8bd-b9b0d32d9d4d

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_a8.hex_8c.Thm_Formalism_MainNotions_Ext_CutA_okpTrace_holds
import Theorems.hex_e4.hex_5b.Thm_Formalism_MainNotions_Ext_CutA_okpNorm_holds
import Theorems.hex_3c.hex_67.Thm_Formalism_MainNotions_Ext_CutA_okpTwoUnits2_holds
import Theorems.hex_a7.hex_30.Thm_Formalism_MainNotions_Ext_CutA_okpUnitsDense_holds
import Theorems.hex_ea.hex_bb.Thm_Formalism_MainNotions_Ext_CutA_phNorm_of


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
theorem _root_.solution (H1 : PhNormOfUnits) (H2 : PhNormClosed) (D : D7) (hOK : PhNormOK D) (he : endInt D)
    (ha : addInt D) (hB : beBiadd D) : phNorm D :=
  phNorm_of H1 H2 D hOK (okpUnitsDense_holds D) (okpTwoUnits2_holds D) (okpTrace_holds D) (okpNorm_holds D) he ha hB
end Formalism.MainNotions.Ext.CutA
