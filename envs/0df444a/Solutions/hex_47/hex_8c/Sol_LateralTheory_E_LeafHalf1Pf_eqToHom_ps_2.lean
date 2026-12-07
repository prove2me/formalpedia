-- Prove2me | solution 2 for LateralTheory.E.LeafHalf1Pf.eqToHom_ps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:34:31.014678+00:00
-- url     : https://prove2.me/submissions/5fa01cb5-9ced-4ff3-baa9-f4ef42802f92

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
theorem solution {M N : Type} [Monoid M] [Monoid N] {x y : SingleObj M × SingleObj N} (h : x = y) :
    eqToHom h = (show x ⟶ y from ((1 : M), (1 : N))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
