-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.realObj_inInfinityX_jsz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:11:22.515802+00:00
-- url     : https://prove2.me/submissions/6bd0aef7-be2d-490f-adbc-b856149e47da

import Mathlib
import Definitions.hex_b3.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocQuad1GHolds
import Definitions.hex_54.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealObjInInfinityXOfG
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DoubleCosetBesselBoundOfBesselUniq
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_fe.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyJSZ
import Theorems.hex_da.hex_10.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_stepIntG_jsz
import Theorems.hex_2c.hex_bf.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_stepConvG_jsz
import Theorems.hex_49.hex_19.Thm_Formalism_L2_SG_Pf_realObj_inInfinityX_ofG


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
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]
namespace Formalism.L2.SG.RealObj.EnergyConvJ
theorem _root_.solution (hJ : PI.BesselMapUniq.BesselMapUniq) {D : Formalism.BasicNotions.D7}
    (hg : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (sc : ℝ)
    (hsc : 0 < sc) : Formalism.L2.SG.RealObj.InInfinityX X u u' sc :=
  Formalism.L2.SG.Pf.realObj_inInfinityX_ofG (stepIntG_jsz hJ) (stepConvG_jsz hJ) hg X u u' sc hsc
end Formalism.L2.SG.RealObj.EnergyConvJ
