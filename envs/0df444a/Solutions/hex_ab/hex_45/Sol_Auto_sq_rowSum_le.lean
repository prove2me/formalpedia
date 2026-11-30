-- Prove2me | solution 1 for Auto.sq_rowSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:14:13.900347+00:00
-- url     : https://prove2.me/submissions/32dbbd3f-69ae-4e4d-8d54-babdd08148d3

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_b0.hex_47.Thm_Auto_rowSum_eq_im

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) :
    rowSum f i x ^ 2 ≤ ‖f i x‖ ^ 2 *
      ‖(∑ j ∈ Finset.univ.filter (· < i), f j x)
        - ∑ j ∈ Finset.univ.filter (i < ·), f j x‖ ^ 2 := by
  set w : ℂ := (∑ j ∈ Finset.univ.filter (· < i), f j x)
    - ∑ j ∈ Finset.univ.filter (i < ·), f j x with hw
  rw [rowSum_eq_im, ← mul_pow, ← RCLike.norm_conj (f i x)]
  have h := Complex.abs_im_le_norm (conj (f i x) * w)
  rw [norm_mul] at h
  nlinarith [h, abs_nonneg (conj (f i x) * w).im, sq_abs (conj (f i x) * w).im,
    norm_nonneg (conj (f i x)), norm_nonneg w]
end Auto
