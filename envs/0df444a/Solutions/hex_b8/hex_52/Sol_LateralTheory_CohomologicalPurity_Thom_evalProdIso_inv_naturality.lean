-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.evalProdIso_inv_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:26.504905+00:00
-- url     : https://prove2.me/submissions/1927be55-bc8f-4701-85e3-7d303fb15a75

import Definitions.hex_bb.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRepPf
import Definitions.hex_4c.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailNervePf
import Theorems.hex_10.hex_40.Thm_LateralTheory_CohomologicalPurity_Thom_evalProdIso_hom_naturality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] LateralTheory.CohomologicalPurity.Thom.evalProdIso_hom_naturality

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution (n : SimplexCategoryᵒᵖ) {A B A' B' : Spc} (f : A ⟶ A') (g : B ⟶ B') :
    (evP n A B).inv ≫ (prod.map f g).app n = prod.map (f.app n) (g.app n) ≫ (evP n A' B').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← evalProdIso_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
end LateralTheory.CohomologicalPurity.Thom
