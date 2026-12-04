-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyMS.lemmaMSStd_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:53:16.404036+00:00
-- url     : https://prove2.me/submissions/ecfca5c3-19b6-45f7-b518-170b1fd3204a

import Mathlib
import Definitions.hex_ef.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMS
import Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
import Theorems.hex_62.hex_81.Thm_Formalism_L2_SG_Pf_Carrier_EnergyMS_typNorm_of
import Theorems.hex_e0.hex_57.Thm_Formalism_L2_SG_Pf_Carrier_EnergyMS_diffProd_holds
import Theorems.hex_fe.hex_89.Thm_Formalism_L2_SG_Pf_Carrier_EnergyMS_discRd_of
import Theorems.hex_67.hex_20.Thm_Formalism_L2_SG_Pf_Carrier_EnergyMS_lemmaMSStd_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain Function
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyMS
open Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Carrier.EnergyMS
theorem _root_.solution (hO : MSOrd) (hT : MSTyp) (hG : StepGSplit) (hC : TypCount) (hE : DiscEF) (hd : DegE)
    {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
    (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) : Formalism.L2.SG.Pf.Carrier.EnergyConst2.LemmaMSStd X u u' ψ := by
  exact lemmaMSStd_of hO hT diffProd_holds (discRd_of hE hd) (typNorm_of hG hC) X u u' ψ
end Formalism.L2.SG.Pf.Carrier.EnergyMS
