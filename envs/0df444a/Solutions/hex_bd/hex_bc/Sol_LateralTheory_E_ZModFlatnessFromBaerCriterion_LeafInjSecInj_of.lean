-- Prove2me | solution 1 for LateralTheory.E.ZModFlatnessFromBaerCriterion.LeafInjSecInj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:58:31.044763+00:00
-- url     : https://prove2.me/submissions/a9f90e25-2d13-40b3-a1f7-0c1b932f6db1

import Definitions.hex_fc.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_TwistTensorRestriction
import Definitions.hex_62.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafInjSecInjOf
import Theorems.hex_22.hex_24.Thm_LateralTheory_E_InjectiveSections_eval_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.InjectiveSections
namespace LateralTheory.E.ZModFlatnessFromBaerCriterion
theorem _root_.solution : LateralTheory.E.ZModFlatnessFromBaerCriterion.LeafInjSecInj := by
  intro q _ M _ U
  have h := eval_injective q M U
  exact Module.injective_module_of_injective_object (ULift.{1} (ZMod q)) (Sec M U)
end LateralTheory.E.ZModFlatnessFromBaerCriterion
