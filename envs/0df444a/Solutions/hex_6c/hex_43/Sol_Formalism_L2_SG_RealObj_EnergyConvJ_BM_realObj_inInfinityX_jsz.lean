-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.BM.realObj_inInfinityX_jsz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:23:21.038537+00:00
-- url     : https://prove2.me/submissions/6f2add15-b974-491b-9436-68e27249a3eb

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_f6.hex_d0.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocQuad1GHolds
import Definitions.hex_fe.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyJSZ
import Definitions.hex_7d.hex_6c.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_RealObjInInfinityXJsz
import Theorems.hex_ad.hex_15.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_stepIntG_jsz
import Theorems.hex_50.hex_d3.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_stepConvG_jsz
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_49.hex_19.Thm_Formalism_L2_SG_Pf_realObj_inInfinityX_ofG
import Theorems.hex_2c.hex_bf.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_stepConvG_jsz
import Theorems.hex_da.hex_10.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_stepIntG_jsz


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
theorem _root_.solution (hJ : CompanionTheory.Lime.BM.UniqGap) {D : Formalism.BasicNotions.D7}
    (hg : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (sc : ℝ)
    (hsc : 0 < sc) : Formalism.L2.SG.RealObj.InInfinityX X u u' sc :=
  Formalism.L2.SG.Pf.realObj_inInfinityX_ofG (Formalism.L2.SG.RealObj.EnergyConvJ.BM.stepIntG_jsz hJ) (Formalism.L2.SG.RealObj.EnergyConvJ.BM.stepConvG_jsz hJ) hg X u u' sc hsc
end Formalism.L2.SG.RealObj.EnergyConvJ.BM
