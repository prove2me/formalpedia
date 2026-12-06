-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.stepConvG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:06:49.226489+00:00
-- url     : https://prove2.me/submissions/63c26ccb-c82e-4c96-bc68-bd81abef20c1

import Mathlib
import Definitions.hex_71.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FinOfWeil
import Definitions.hex_b3.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocQuad1GHolds
import Theorems.hex_6a.hex_96.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_locQuad1_G_holds
import Theorems.hex_74.hex_bb.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_locQuadGG_G_holds
import Theorems.hex_42.hex_c9.Thm_Formalism_L2_S_Pv_ConvG_stepConvG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.S.Pv.ConvG
open scoped InnerProductSpace ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {D : D7}
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]
namespace Formalism.L2.SG.RealObj.EnergyConvJ
theorem _root_.solution (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) : StepConvG :=
  stepConvG_of (locQuadGG_G_holds hI) (locQuad1_G_holds hI)
end Formalism.L2.SG.RealObj.EnergyConvJ
