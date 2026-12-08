-- Prove2me | solution 2 for GlobalTheory.HermForm.comap_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:44:18.743895+00:00
-- url     : https://prove2.me/submissions/d0ff0c86-437b-4b48-a7a1-a0014bda8d80

import Mathlib
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory
open GlobalTheory.HermForm
variable {R M N P : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable (h : HermForm R M)
theorem solution (f : N →ₗ[R] M) (g : P →ₗ[R] N) :
    h.comap (f ∘ₗ g) = (h.comap f).comap g := by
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
  | (try unfold h.comap; try unfold comap; first | rfl | ring | abel | norm_num | simp_all | grind)
