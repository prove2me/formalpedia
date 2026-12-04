-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointPinNorm.normBridge_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:47:29.221041+00:00
-- url     : https://prove2.me/submissions/ebaccb8f-83cf-4fcb-afbd-1d275c090e1b

import Mathlib
import Definitions.hex_a4.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPin
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_e8.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPinNorm
import Theorems.hex_59.hex_18.Thm_Formalism_L2_SG_Pf_Carrier_JointPinNorm_hSsgs_holds
import Theorems.hex_e1.hex_8e.Thm_Formalism_L2_SG_Pf_Carrier_JointPinNorm_orbDirac_holds
import Theorems.hex_fe.hex_2a.Thm_Formalism_L2_SG_Pf_Carrier_JointPinNorm_cosetOf_holds
import Theorems.hex_ac.hex_0b.Thm_Formalism_L2_SG_Pf_Carrier_JointPinNorm_relDiag_holds
import Theorems.hex_4c.hex_95.Thm_Formalism_L2_SG_Pf_Carrier_JointPinNorm_normBridge_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPinNorm
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
  Formalism.L2.SG.Pf.Carrier.JointQuot Formalism.L2.SG.Pf.Carrier.EnergyFinal Formalism.L2.SG.Pf.Carrier.EnergyPlace
  Formalism.L2.SG.Pf.Carrier.JointPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Carrier.JointPinNorm
theorem _root_.solution (P : Parts X u u') (hr : P.S.G.r = D.R.rS) (hSt : StOne X u u') (hZ : ZhatTr P hr) :
    NormBridge P hr :=
  normBridge_of P hr orbDirac_holds hSsgs_holds cosetOf_holds relDiag_holds hSt hZ
end Formalism.L2.SG.Pf.Carrier.JointPinNorm
