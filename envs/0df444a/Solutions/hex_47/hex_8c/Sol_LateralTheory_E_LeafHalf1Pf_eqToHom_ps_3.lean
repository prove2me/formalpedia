-- Prove2me | solution 3 for LateralTheory.E.LeafHalf1Pf.eqToHom_ps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:11:04.185835+00:00
-- url     : https://prove2.me/submissions/03466cce-5c8b-430b-9abd-819236b6eb88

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
