-- Prove2me | solution 3 for GlobalTheory.HermForm.sum_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:16:58.161204+00:00
-- url     : https://prove2.me/submissions/c7d2ce33-2d59-4c96-bfdc-4daf4c9fc3f6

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
theorem solution {ι : Type*} (s : Finset ι) (f : ι → M) (y : M) :
    h (∑ i ∈ s, f i) y = ∑ i ∈ s, h (f i) y := by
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
