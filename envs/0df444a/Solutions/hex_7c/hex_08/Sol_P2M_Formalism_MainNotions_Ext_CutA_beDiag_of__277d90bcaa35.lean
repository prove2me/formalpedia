-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Ext_CutA_beDiag_of__277d90bcaa35
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T03:24:35.083495+00:00
-- url     : https://prove2.me/submissions/670d4323-3f1a-4d5b-9e83-574b5946b74d

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_87.hex_fe.Thm_Formalism_MainNotions_Ext_CutA_beDiag_of
import Theorems.hex_a8.hex_8c.Thm_Formalism_MainNotions_Ext_CutA_okpTrace_holds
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
theorem solution (H : BeDiagG) (D : D7) (he : endInt D) (ha : addInt D) (hn : phNorm D) (hb : beConj D)
    (hB : beBiadd D) : beDiag D := by
  exact Formalism.MainNotions.Ext.CutA.beDiag_of (H) (D) (Formalism.MainNotions.Ext.CutA.okpTrace_holds D) (he) (ha) (hn) (hb) (hB)
