-- Prove2me | solution 1 for Auto.abs_imForm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:03:20.922134+00:00
-- url     : https://prove2.me/submissions/a326be20-0040-431e-b697-d0eb64efe8ba

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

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
    |imForm f i j x| ≤ ‖f i x‖ * ‖f j x‖ := by
  unfold imForm
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
end Auto
