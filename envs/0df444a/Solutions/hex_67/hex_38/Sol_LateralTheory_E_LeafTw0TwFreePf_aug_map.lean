-- Prove2me | solution 1 for LateralTheory.E.LeafTw0TwFreePf.aug_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:41:33.044708+00:00
-- url     : https://prove2.me/submissions/2ebe077f-d69e-4e1b-a295-ea2f4aebda23

import Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
import Definitions.hex_46.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0TwFreeOf
import Theorems.hex_41.hex_68.Thm_LateralTheory_E_LeafTw0TwFreePf_aug_mk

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0TwFreePf
namespace LateralTheory.E.LeafTw0TwFreePf
theorem _root_.solution (q : ℕ) (A B : CommRingCat.{0}) (g : A ⟶ B) (ζ : Prim q A) :
    aug q B (((twF q 0).map g).hom (Submodule.Quotient.mk (Finsupp.single ζ 1))) = 1 := by
  show aug q B (Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map g.hom) (Finsupp.single ζ 1))) = 1
  rw [Finsupp.mapDomain_single]
  exact aug_mk q B _
end LateralTheory.E.LeafTw0TwFreePf
