-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.rowNGC_of_pinned
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:24:54.816334+00:00
-- url     : https://prove2.me/submissions/eca41d01-82b5-4e95-802f-7a4ae151764f

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Theorems.hex_cd.hex_e1.Thm_Formalism_L2_SG_NGAnalytic_rowNGC_of_merged
import Theorems.hex_aa.hex_ea.Thm_Formalism_L2_SG_NGAnalytic_tieOfCtx_of
import Theorems.hex_7e.hex_2a.Thm_Formalism_L2_SG_NGAnalytic_merged_of
import Theorems.hex_ec.hex_77.Thm_Formalism_L2_SG_NGAnalytic_stepAnalyticC_of_steps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGAnalytic
theorem _root_.solution (hR : PN.RowNGJoint) (hCh : PN.NGChain) (hX : NondegenerateGramTuple) (hB : StepChoiceConstantsC)
    (hE : StepPinExists)
    (hV : StepVanishPinned) (hL : StepLocGenPinnedC) (hT : StepThmBPinnedC) (hQ : CorankOneEquivalence) (hN : StepNormals)
    (hP : StepPoints) (hO : StepNormOne) : RowNGC := rowNGC_of_merged hR hCh (merged_of (tieOfCtx_of hX) hB (stepAnalyticC_of_steps hE hV hL hT)) hQ hN hP hO
end Formalism.L2.SG.NGAnalytic
