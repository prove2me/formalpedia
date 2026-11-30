-- Prove2me | solution 1 for LateralTheory.E.LeafSmoothOfNormalPf.smooth_of_stalks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:53:20.782962+00:00
-- url     : https://prove2.me/submissions/8d8bee08-b5b6-4bad-9927-0c919bbb5ee0

import Definitions.hex_5c.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_LeafModelCurveCut
import Definitions.hex_5e.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_LeafSmoothOfNormalPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafSmoothOfNormalPf
namespace LateralTheory.E.LeafSmoothOfNormalPf
theorem _root_.solution (Ω : Type) [Field Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω) [LocallyOfFiniteType c]
    (h : ∀ y : C, (c.stalkMap y).hom.FormallySmooth) : Smooth c := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  exact top_le_iff.mp fun y _ => h y
end LateralTheory.E.LeafSmoothOfNormalPf
