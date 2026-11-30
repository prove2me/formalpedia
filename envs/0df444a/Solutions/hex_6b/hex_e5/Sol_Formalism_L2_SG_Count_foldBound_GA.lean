-- Prove2me | solution 1 for Formalism.L2.SG.Count.foldBound_GA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:47:34.337169+00:00
-- url     : https://prove2.me/submissions/5c8fae64-f033-497d-9d77-6b5e0b2cb14a

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_de.hex_ac.Thm_Formalism_L2_SG_FoldBound_foldBound_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG
namespace Formalism.L2.SG.Count
theorem _root_.solution (I : AutInst) (hR : FoldReady I) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] :
    @FoldBound.FoldBound I.GA _ _ _ hR.1 hR.2.1 _ hR.2.2.2.1 (I.muA μf) (muA_isHaar I μf) := by
  exact @FoldBound.foldBound_holds I.GA _ _ _ hR.1 hR.2.1 _ hR.2.2.2.1 (I.muA μf) (muA_isHaar I μf)
end Formalism.L2.SG.Count
