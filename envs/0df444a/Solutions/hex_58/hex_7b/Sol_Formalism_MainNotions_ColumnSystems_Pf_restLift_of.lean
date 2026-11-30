-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restLift_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:35:10.926132+00:00
-- url     : https://prove2.me/submissions/62dfbabf-99d3-41fb-98b6-242ad45bcc14

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Theorems.hex_14.hex_00.Thm_Formalism_MainNotions_ColumnSystems_Pf_liftAt_of
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h : RestLiftVec) : RestLift :=
  TransportedAlt.mono (fun _ _ _ _ _ _ _ _ _ _ ⟨Ct0, h0, hCt⟩ => ⟨Ct0, h0, fun Ct h' => liftAt_of (hCt Ct h')⟩) h
end Formalism.MainNotions.ColumnSystems.Pf
