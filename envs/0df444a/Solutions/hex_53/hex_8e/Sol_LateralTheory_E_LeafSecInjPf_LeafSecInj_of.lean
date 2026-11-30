-- Prove2me | solution 1 for LateralTheory.E.LeafSecInjPf.LeafSecInj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:02:33.101171+00:00
-- url     : https://prove2.me/submissions/2c1bc23e-3832-4a27-88e3-378623992c90

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_ec.hex_fc.Def_Development_EtaleCohomology_EtaleSheaves_LeafSecInjPf
import Theorems.hex_12.hex_51.Thm_LateralTheory_E_LeafSecInjPf_secInj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafSecInjPf
universe u v w
namespace LateralTheory.E.LeafSecInjPf
theorem _root_.solution : LateralTheory.E.LeafTensQIsoPf.LeafSecInj := by
  intro R _ F hF U
  have h := secInj R F hF U
  exact (Module.injective_iff_injective_object (ULift.{1} R) (Sec F U)).mpr h
end LateralTheory.E.LeafSecInjPf
