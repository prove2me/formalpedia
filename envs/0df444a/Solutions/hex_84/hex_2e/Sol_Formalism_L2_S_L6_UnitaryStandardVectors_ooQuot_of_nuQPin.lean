-- Prove2me | solution 1 for Formalism.L2.S.L6.UnitaryStandardVectors.ooQuot_of_nuQPin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:49:25.434345+00:00
-- url     : https://prove2.me/submissions/e99e8d26-d327-4d06-8427-3d6c508766f1

import Mathlib
import Definitions.hex_9c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UMatMulInv
import Definitions.hex_21.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OoQuotOfNuQPin
import Theorems.hex_eb.hex_63.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_stVSec_holds
import Theorems.hex_49.hex_5e.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_ooQuot_geo
import Theorems.hex_1c.hex_ec.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stRel_holds
import Theorems.hex_f0.hex_0f.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stVGeo_of_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix Topology
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.L6 Formalism.L2.S.L6.UnitaryStandardVectors
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier.JointQuot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1))
  (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.S.L6.UnitaryStandardVectors
theorem _root_.solution (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (hN : NuQPin X u u' νq) :
    ∃ νl, (∀ w, OkPt X u u' w → LocPin X u u' w νl) ∧ Formalism.L2.SG.Pf.Carrier.JointPf.OOQuot X u u' νq νl :=
  ooQuot_geo X u u' νq hN (stRel_holds X u u') (stVGeo_of_sec X u u' (stVSec_holds X u u'))
end Formalism.L2.S.L6.UnitaryStandardVectors
