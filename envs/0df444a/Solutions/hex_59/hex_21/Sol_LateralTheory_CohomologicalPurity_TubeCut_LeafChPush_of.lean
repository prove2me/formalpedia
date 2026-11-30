-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafChPush_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:29.604816+00:00
-- url     : https://prove2.me/submissions/6561b65c-4eff-4eb3-9ac1-ced2618c3786

import Definitions.hex_8a.hex_6c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelPf
import Definitions.hex_36.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChPushPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : LeafChPush := by
  intro q P
  have h : IsPushout P.hom P.hom (dbl.inl P) (dbl.inr P) := IsPushout.of_hasPushout _ _
  exact (chains (ZMod q)).map_isPushout h
end LateralTheory.CohomologicalPurity.TubeCut
