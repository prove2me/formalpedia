-- Prove2me | solution 2 for GlobalTheory.CubeLift.rd_avg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:36.803104+00:00
-- url     : https://prove2.me/submissions/b388a4a7-0ff8-4973-a0f8-25e1f3289e05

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
theorem solution (I : Ideal A) (u : A[X × Y]) : rd I (avg u) = avg (rd I u) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
