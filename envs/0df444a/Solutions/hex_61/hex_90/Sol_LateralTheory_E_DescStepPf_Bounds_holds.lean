-- Prove2me | solution 1 for LateralTheory.E.DescStepPf.Bounds_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:13.600821+00:00
-- url     : https://prove2.me/submissions/d5487c93-217f-43ce-a039-c004151ac6a1

import Definitions.hex_a7.hex_fb.Def_Development_EtaleCohomology_EtaleSheaves_DescentInduction
import Definitions.hex_d9.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_DescentInduction_Bounds
import Theorems.hex_57.hex_b0.Thm_LateralTheory_E_DescStepPf_bounds_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.DescStepPf
namespace LateralTheory.E.DescStepPf
theorem _root_.solution : Bounds := fun R _ F E =>
  ⟨bounds_le R E, by unfold res; infer_instance,
    fun m => by unfold res; exact InjectiveResolution.instInjectiveXIntCochainComplex (injectiveResolution F) m⟩
end LateralTheory.E.DescStepPf
