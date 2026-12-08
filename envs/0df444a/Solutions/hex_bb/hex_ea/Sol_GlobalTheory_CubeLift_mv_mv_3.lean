-- Prove2me | solution 3 for GlobalTheory.CubeLift.mv_mv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:34.770659+00:00
-- url     : https://prove2.me/submissions/9d82de0a-1720-470f-936c-a23172f44e15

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
  | (try unfold g.comp; first | rfl | ring | abel | norm_num | simp_all | grind)
