-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyFinal.BM.stepIntG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:07.907725+00:00
-- url     : https://prove2.me/submissions/ff2f3840-8ea9-4ddf-bb99-9dfbbc504987

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_e3.hex_f0.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_WeilPairJ
import Definitions.hex_d8.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyFinal
import Definitions.hex_87.hex_4a.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EFinal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d1.hex_03.Thm_Formalism_L2_SG_Pf_LocF_locFactor_holds
import Theorems.hex_6f.hex_e6.Thm_Formalism_L2_SG_Pf_WuBL_l2RightTranslation_thm
import Theorems.hex_40.hex_ae.Thm_Formalism_L2_SG_Pf_WuBL_parameter_gap_of_hypothesis
import Theorems.hex_cc.hex_f6.Thm_Formalism_L2_SG_Pf_WuBL_reproduction_translation
import Theorems.hex_ff.hex_9f.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_BM_stepIntG_of
import Theorems.hex_d1.hex_f2.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_stepIntG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyFinal
open Formalism.L2.SG.RealObj.EnergyFinal.BM
namespace Formalism.L2.SG.RealObj.EnergyFinal.BM
theorem _root_.solution (hI : CompanionTheory.Lime.BM.Inputs2) : Formalism.L2.SG.RealObj.EnergyInt.StepIntG :=
  Formalism.L2.SG.RealObj.EnergyIntLoc.BM.stepIntG_of hI Formalism.L2.SG.Pf.WuBL.reproduction_translation Formalism.L2.SG.Pf.WuBL.l2RightTranslation_thm
    Formalism.L2.SG.Pf.WuBL.parameter_gap_of_hypothesis (fun _ hG _ _ C => Formalism.L2.SG.Pf.LocF.locFactor_holds hG C)
end Formalism.L2.SG.RealObj.EnergyFinal.BM
