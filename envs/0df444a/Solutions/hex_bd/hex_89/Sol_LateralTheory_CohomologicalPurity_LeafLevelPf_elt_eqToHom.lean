-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafLevelPf.elt_eqToHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:39.742649+00:00
-- url     : https://prove2.me/submissions/b318a6e2-e2c5-4fbb-9384-81c6a8e364ae

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_21.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLevelPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafLevelPf
open LateralTheory.CohomologicalPurity.TubeCut
variable {J : Type} [SmallCategory J]
namespace LateralTheory.CohomologicalPurity.LeafLevelPf
theorem _root_.solution {F : J ⥤ Type} {a b : F.Elements} (h : a = b) :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by subst h; rfl
end LateralTheory.CohomologicalPurity.LeafLevelPf
