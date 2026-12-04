-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointPinJB.jointBridge_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:54:02.042481+00:00
-- url     : https://prove2.me/submissions/12ff172b-615f-44b9-8ffd-5fb8af826fdf

import Mathlib
import Definitions.hex_a4.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPin
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_99.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPinJB
import Theorems.hex_9f.hex_5d.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_zhatConj_holds
import Theorems.hex_06.hex_e0.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_gPosScale_holds
import Theorems.hex_82.hex_c8.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_monoPt_holds
import Theorems.hex_c3.hex_85.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_measConj_holds
import Theorems.hex_b5.hex_db.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_jvConj_holds
import Theorems.hex_eb.hex_e4.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_jointBridge_of_steps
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
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPinJB
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
  Formalism.L2.SG.Pf.Carrier.JointQuot Formalism.L2.SG.Pf.Carrier.JointPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Carrier.JointPinJB
theorem _root_.solution (P : Parts X u u') (sc : ℝ) (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k)
    (hRT : RelTr P sc i0 i0') (hOV : OrbVecAt P sc i0 i0') : JointBridge P sc i0 i0' :=
  jointBridge_of_steps P sc i0 i0' jvConj_holds zhatConj_holds gPosScale_holds monoPt_holds hRT measConj_holds hOV
end Formalism.L2.SG.Pf.Carrier.JointPinJB
