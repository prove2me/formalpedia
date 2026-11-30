-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafPairPf.ext_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:56:03.418311+00:00
-- url     : https://prove2.me/submissions/3c7aa451-c505-49ff-ba12-233b6c82cb6f

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Definitions.hex_88.hex_5c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPairPf
import Theorems.hex_42.hex_63.Thm_LateralTheory_CohomologicalPurity_LeafPairPf_gen_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.KummerTheory.FlasquePf
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafPairPf
namespace LateralTheory.CohomologicalPurity.LeafPairPf
theorem _root_.solution {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}} (m m' : (free R).obj (yoneda.obj X) ⟶ G)
    (h : DictPf.ev m = DictPf.ev m') : m = m' := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ G.property
  ext V : 2
  apply ModuleCat.free_hom_ext
  intro x
  change (m.hom.app V).hom (freeGen R (yoneda.obj X) V.unop x.down) = (m'.hom.app V).hom (freeGen R (yoneda.obj X) V.unop x.down)
  rw [gen_eq m x.down, gen_eq m' x.down, h]
end LateralTheory.CohomologicalPurity.LeafPairPf
