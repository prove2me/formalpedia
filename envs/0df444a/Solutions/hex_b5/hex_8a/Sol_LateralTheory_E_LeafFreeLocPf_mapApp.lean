-- Prove2me | solution 1 for LateralTheory.E.LeafFreeLocPf.mapApp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:38.927869+00:00
-- url     : https://prove2.me/submissions/e548f52a-2d5d-4ce9-bf31-e283a5ff3730

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_cb.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_LeafFreeLocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafFreeLocPf
namespace LateralTheory.E.LeafFreeLocPf
theorem _root_.solution (R : Type) [CommRing R] {X Y : PSh} (φ : X ⟶ Y) (V : Scheme.{0}) (z : ((freeP R).obj X).obj (op V)) :
    (((freeP R).map φ).app (op V)).hom z =
      Finsupp.mapDomain (fun x : ULift (X.obj (op V)) => ULift.up (φ.app (op V) x.down)) z := rfl
end LateralTheory.E.LeafFreeLocPf
