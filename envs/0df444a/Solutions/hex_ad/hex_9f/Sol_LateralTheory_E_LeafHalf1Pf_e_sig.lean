-- Prove2me | solution 1 for LateralTheory.E.LeafHalf1Pf.e_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:19.613797+00:00
-- url     : https://prove2.me/submissions/65916696-0ee9-446e-90ec-04090191f009

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf
namespace LateralTheory.E.LeafHalf1Pf
theorem _root_.solution (a b : ℕ) : sig a b ≫ glNat (a + b) = pr1 a b ≫ blockNat a b := by
  ext A
  exact CategoryTheory.Functor.hext (fun _ => rfl) (fun v w p => HEq.rfl)
end LateralTheory.E.LeafHalf1Pf
