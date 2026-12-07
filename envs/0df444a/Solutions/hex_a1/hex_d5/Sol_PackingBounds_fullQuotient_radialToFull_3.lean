-- Prove2me | solution 3 for PackingBounds.fullQuotient_radialToFull
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:58:13.941861+00:00
-- url     : https://prove2.me/submissions/bd58b958-193b-4bdd-9b6b-2ec8c16ea993

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap Topology
open PackingBounds
theorem solution {d : ℕ}
    (f : CohnElkies.Admissible d) :
    fullQuotient (radialToFull f) = CohnElkies.quotient f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
