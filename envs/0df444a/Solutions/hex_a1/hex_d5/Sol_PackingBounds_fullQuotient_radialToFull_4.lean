-- Prove2me | solution 4 for PackingBounds.fullQuotient_radialToFull
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:19.962502+00:00
-- url     : https://prove2.me/submissions/cd6b3515-45a7-4524-aa1f-a53f743689d3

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fullQuotient; try unfold radialToFull; try unfold CohnElkies.quotient; first | rfl | omega | ring | norm_num | simp_all | grind)
