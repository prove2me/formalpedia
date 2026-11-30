-- Prove2me | solution 1 for commutator_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:35.848972+00:00
-- url     : https://prove2.me/submissions/0ccda731-8ab6-4895-92ec-73c2b4098b5f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ae.hex_b5.Thm_projE0_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal
theorem _root_.solution : shiftAdj * shift - shift * shiftAdj = projE0 := by
  ext x n
  rw [projE0_apply]
  cases n with
  | zero =>
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, lp.coeFn_sub,
      Pi.sub_apply, shiftAdj_apply, show ∀ y : L2N, shift y 0 = 0 from fun _ => rfl]
    simp [show ∀ (y : L2N) (n : ℕ), shift y (n + 1) = y n from fun _ _ => rfl]
  | succ n => simp [show ∀ (y : L2N) (n : ℕ), shift y (n + 1) = y n from fun _ _ => rfl]
