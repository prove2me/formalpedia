-- Prove2me | solution 2 for PositivityTheory.RgUd.Form.U.Lift2.uLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:01.275812+00:00
-- url     : https://prove2.me/submissions/0a1c13eb-367e-4977-b6a7-e7d56788fd8d

import Definitions.hex_dc.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_MeasurableSpaceFourthLift
import Definitions.hex_72.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_ULiftOfAbs
import Definitions.hex_cb.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_ULift
import Theorems.hex_5b.hex_98.Thm_PositivityTheory_RgUd_Form_U_Lift2_absLift
import Theorems.hex_93.hex_bf.Thm_PositivityTheory_RgUd_Form_U_Lift2_uLift_of_abs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Lift2
theorem _root_.solution : PositivityTheory.RgUd.Form.U.ULift k := uLift_of_abs absLift
end PositivityTheory.RgUd.Form.U.Lift2
