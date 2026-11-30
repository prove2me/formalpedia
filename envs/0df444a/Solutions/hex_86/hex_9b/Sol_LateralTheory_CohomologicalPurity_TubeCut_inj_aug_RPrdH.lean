-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.inj_aug_RPrdH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:39:22.086241+00:00
-- url     : https://prove2.me/submissions/df7f7632-416c-4328-8262-cee26f6922b8

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_6f.hex_1f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdHocPfX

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
theorem _root_.solution {J : Type} [SmallCategory J] (D : J ⥤ PSh) {X : Scheme.{0}} (c : ∀ j, D.obj j ⟶ yoneda.obj X)
    (hc : Coc D c) (N : SimplexCategoryᵒᵖ) (σ : Fin (N.unop.len + 1) ⥤ J) :
    inj D N σ ≫ ((aug c hc).app N : (hoc D).obj N ⟶ yoneda.obj X) = c (σ.obj 0) := by
  ext U x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hc _ _ (σ.map (homOfLE (Fin.zero_le 0)))) U) x
end LateralTheory.CohomologicalPurity.TubeCut
