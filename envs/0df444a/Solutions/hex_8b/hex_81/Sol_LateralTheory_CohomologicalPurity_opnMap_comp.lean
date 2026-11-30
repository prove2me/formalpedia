-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.opnMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:49.114926+00:00
-- url     : https://prove2.me/submissions/680b8c09-e2d3-418a-964d-e9ac64df0eaa

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_0b.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExcPf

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
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution {X'' X' X : Scheme.{0}} (f : X'' ⟶ X') (g : X' ⟶ X) (U'' : X''.Opens) (U' : X'.Opens)
    (U : X.Opens) (h1 : U'' ≤ f ⁻¹ᵁ U') (h2 : U' ≤ g ⁻¹ᵁ U) (h : U'' ≤ (f ≫ g) ⁻¹ᵁ U) :
    opnMap (f ≫ g) U'' U h = opnMap f U'' U' h1 ≫ opnMap g U' U h2 := by
  apply Arrow.hom_ext
  · change sch.map _ = sch.map _ ≫ sch.map _
    rw [← Functor.map_comp, Scheme.Hom.resLE_comp_resLE]
  · change sch.map _ = sch.map _ ≫ sch.map _
    rw [Functor.map_comp]
end LateralTheory.CohomologicalPurity
