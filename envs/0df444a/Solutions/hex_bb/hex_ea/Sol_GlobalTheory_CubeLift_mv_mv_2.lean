-- Prove2me | solution 2 for GlobalTheory.CubeLift.mv_mv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:31.524484+00:00
-- url     : https://prove2.me/submissions/bffd7f02-f72e-4014-a407-95777af8b4fe

import Mathlib
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsNilpotentOfRd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AddMonoidAlgebra
open GlobalTheory GlobalTheory.CubeLift
variable {A : Type} [CommRing A] {X Y W : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W]
theorem solution (g : Y →+ W) (f : X →+ Y) (u : A[X]) : mv g (mv f u) = mv (g.comp f) u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
