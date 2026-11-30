-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.DictPf.eq_ofSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:06.702176+00:00
-- url     : https://prove2.me/submissions/0df49bc9-83ea-43af-969c-9798ad25a2a7

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Definitions.hex_fb.hex_52.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEvPf
import Theorems.hex_b9.hex_fc.Thm_P2M_LateralTheory_CohomologicalPurity_DictPf_ev_res__ee4b057e8738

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}}
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution (m : (free R).obj (yoneda.obj X) ⟶ G) : m = ofSec G (ev m) := by
  apply ((sheafificationAdjunction _ _).homEquiv _ G).injective
  unfold ofSec
  rw [Equiv.apply_symm_apply]
  apply NatTrans.ext
  funext V
  apply ModuleCat.free_hom_ext
  intro x
  change (m.hom.app V).hom (freeGen R (yoneda.obj X) V.unop x.down) = _
  rw [ev_res']
  unfold toG
  symm
  change ModuleCat.freeDesc _ (ModuleCat.freeMk x) = _
  refine (ModuleCat.freeDesc_apply _ _).trans ?_
  rfl
end LateralTheory.CohomologicalPurity.DictPf
