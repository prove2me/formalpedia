-- Prove2me | solution 3 for SpherePacking.Alternative.radialSymmetrizationAverage_schwartz_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:59.681671+00:00
-- url     : https://prove2.me/submissions/66037221-4b35-477c-a567-1f6128996bb3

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
open MeasureTheory
open scoped FourierTransform Real Topology
open SpherePacking SpherePacking.Alternative
theorem solution
    {d : ℕ} {f g : Schwartz d}
    (haverage : ∀ x : Ambient d,
      g x = radialSymmetrizationAverage f x) :
    g 0 = f 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
