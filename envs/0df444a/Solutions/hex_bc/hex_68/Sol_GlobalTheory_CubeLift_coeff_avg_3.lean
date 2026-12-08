-- Prove2me | solution 3 for GlobalTheory.CubeLift.coeff_avg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:56.100487+00:00
-- url     : https://prove2.me/submissions/102af7de-c3de-4650-a00d-f875830ce3ab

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
  | (try unfold avg; try unfold coeff; try unfold u.coeff; first | rfl | ring | abel | norm_num | simp_all | grind)
