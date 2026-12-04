-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.stVGeo_of_ker_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:53:09.231488+00:00
-- url     : https://prove2.me/submissions/b913763c-fbaa-4063-a198-e00083fccf80

import Mathlib
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
import Theorems.hex_6e.hex_36.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stVGeo_of_chart
import Theorems.hex_c9.hex_44.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stVChart_of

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (hK : StVKer X u u')
    (hS : StVSec X u u') : StVGeo X u u' := stVGeo_of_chart X u u' (stVChart_of X u u' hK hS)
end Formalism.L2.SG.Pf.Carrier.JointQuot
