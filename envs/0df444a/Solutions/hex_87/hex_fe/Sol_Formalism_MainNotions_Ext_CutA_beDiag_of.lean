-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.beDiag_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:51:28.93947+00:00
-- url     : https://prove2.me/submissions/179d407e-9900-434f-9e63-88d69255249c

import Definitions.hex_c9.hex_75.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CubeOfTwoIdentities
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Definitions.hex_be.hex_af.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhIsotropicOf
import Theorems.hex_fa.hex_5f.Thm_Formalism_MainNotions_Ext_CutA_okpSwap_holds
import Theorems.hex_65.hex_72.Thm_Formalism_MainNotions_Ext_CutA_okpTwo_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext
set_option maxHeartbeats 400000
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution (H : BeDiagG) (D : D7) (ht : OkpTrace D) (he : endInt D)
    (ha : addInt D) (hn : phNorm D) (hb : beConj D) (hB : beBiadd D) : beDiag D := by
  intro p _ cc δ g hA hp
  have h2 := hn p cc δ g hA hp ((2 : ℂ_[p]), (2 : ℂ_[p])) (okpTwo_holds D p g.lam)
  exact H p g (OKp D g.lam) hA.2.2.2.2 (fun α hα => okpSwap_holds D p g.lam α hα)
    (he p cc δ g hA) (ha p cc δ g hA).1 (fun α hα => ht p g.lam α hα) h2
    (hb p cc δ g hA hp) (hB p cc δ g hA).1
end Formalism.MainNotions.Ext.CutA
