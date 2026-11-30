-- Prove2me | solution 1 for LateralTheory.E.LeafHalf1Pf.singleObj_eqToHom_eq_monoid_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:24.281123+00:00
-- url     : https://prove2.me/submissions/9aa5b365-4d0d-4465-83b3-184c82dafac6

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
theorem _root_.solution {M : Type} [Monoid M] {x y : SingleObj M} (h : x = y) : eqToHom h = (show x ⟶ y from (1 : M)) := by
  cases h; rfl
end LateralTheory.E.LeafHalf1Pf
