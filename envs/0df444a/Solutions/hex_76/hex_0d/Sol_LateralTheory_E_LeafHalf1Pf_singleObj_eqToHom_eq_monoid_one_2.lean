-- Prove2me | solution 2 for LateralTheory.E.LeafHalf1Pf.singleObj_eqToHom_eq_monoid_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:05.394559+00:00
-- url     : https://prove2.me/submissions/11ed0c99-dafc-4c6c-a22c-317629ea58ed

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
theorem solution {M : Type} [Monoid M] {x y : SingleObj M} (h : x = y) : eqToHom h = (show x ⟶ y from (1 : M)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
