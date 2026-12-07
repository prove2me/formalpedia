-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.BM.stepConvG_jsz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:40.324214+00:00
-- url     : https://prove2.me/submissions/2911464f-78ea-48fe-968b-fa923d5b44ad

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_f6.hex_d0.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocQuad1GHolds
import Definitions.hex_fe.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyJSZ
import Definitions.hex_7d.hex_6c.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_RealObjInInfinityXJsz
import Theorems.hex_dc.hex_b7.Thm_CompanionTheory_Lime_BM_inputs2_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_21.hex_4f.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_stepConvG_holds
import Theorems.hex_9f.hex_15.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_stepConvG_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
open Formalism.L2.SG.RealObj.EnergyConvJ.BM
namespace Formalism.L2.SG.RealObj.EnergyConvJ.BM
theorem _root_.solution (hJ : CompanionTheory.Lime.BM.UniqGap) : Formalism.L2.S.Pv.ConvG.StepConvG :=
  Formalism.L2.SG.RealObj.EnergyConvJ.BM.stepConvG_holds (CompanionTheory.Lime.BM.inputs2_of hJ)
end Formalism.L2.SG.RealObj.EnergyConvJ.BM
