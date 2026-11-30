-- Prove2me | solution 1 for Auto.symForm_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:47:14.194614+00:00
-- url     : https://prove2.me/submissions/8e2cd25e-d2ff-4346-b206-4e60d2e323b8

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (i j : Fin N) (x : α) :
    symForm f i j x = symForm f j i x := by
  unfold symForm
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h, if_neg (asymm h), if_pos h]
  · subst h; simp
  · rw [if_neg (asymm h), if_pos h, if_pos h]
end Auto
