-- Prove2me | solution 1 for LateralTheory.E.LeafMapWPf.gmap_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:14:50.288546+00:00
-- url     : https://prove2.me/submissions/d0f262e2-7e51-4fa2-be04-22d9d8e3c337

import Definitions.hex_a9.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing
import Definitions.hex_10.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LeafMapWPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf LateralTheory.E.HalfDegreeVanishing
open LateralTheory LateralTheory.E LateralTheory.E.LeafMapWPf
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))
namespace LateralTheory.E.LeafMapWPf
theorem _root_.solution : gmap V W ≫ PGL.pr b = f2 V W ≫ PB.pr _ ≫ W := by
  ext n X x
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  erw [Category.id_comp, Category.comp_id]
  rfl
end LateralTheory.E.LeafMapWPf
