-- Prove2me | solution 2 for GlobalTheory.CubeLift.coeff_avg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:54.633707+00:00
-- url     : https://prove2.me/submissions/e732898a-72c5-47f4-acee-97b081db4ccf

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
theorem solution (u : A[X × Y]) (y : Y) : (avg u).coeff y = u.coeff (0, y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
