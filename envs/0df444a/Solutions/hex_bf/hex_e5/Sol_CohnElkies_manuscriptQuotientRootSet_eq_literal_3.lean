-- Prove2me | solution 3 for CohnElkies.manuscriptQuotientRootSet_eq_literal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:50:37.209403+00:00
-- url     : https://prove2.me/submissions/6771cef6-ff08-486c-8937-55bcd15079b7

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option maxHeartbeats 1600000
noncomputable section
open Filter
open scoped Topology
open CohnElkies
theorem solution (d : ℕ) :
    manuscriptQuotientRootSet d =
      {q : ℝ | ∃ f : Admissible d,
        quotient f ^ ((d : ℝ)⁻¹) = q} := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
