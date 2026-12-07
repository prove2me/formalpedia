-- Prove2me | solution 2 for LateralTheory.E.LeafHalf1Pf.e_sig
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:13.887196+00:00
-- url     : https://prove2.me/submissions/89ccfe17-ae53-4f00-8c13-f3e0258022b5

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
theorem solution (a b : ℕ) : sig a b ≫ glNat (a + b) = pr1 a b ≫ blockNat a b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
