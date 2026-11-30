-- Prove2me | solution 1 for LateralTheory.E.LeafLocalExtendPf.existence_of_isProper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:55:21.999533+00:00
-- url     : https://prove2.me/submissions/6d346006-090e-4aa3-aa5d-3dab9a18d156

import Definitions.hex_87.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtendCut
import Definitions.hex_1f.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocalExtendPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafLocalExtendPf
namespace LateralTheory.E.LeafLocalExtendPf
theorem _root_.solution {X S : Scheme.{0}} (p : X ⟶ S) [IsProper p] :
    ValuativeCriterion.Existence p := by
  have : (ValuativeCriterion.Existence ⊓ @QuasiCompact) p := by
    rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
  exact this.1
end LateralTheory.E.LeafLocalExtendPf
