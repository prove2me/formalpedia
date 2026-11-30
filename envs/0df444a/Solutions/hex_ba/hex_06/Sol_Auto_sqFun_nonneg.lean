-- Prove2me | solution 1 for Auto.sqFun_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:40:32.967619+00:00
-- url     : https://prove2.me/submissions/fcb60b34-18a2-4968-9ca8-f15aad05563f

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
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (x : α) : 0 ≤ sqFun f x :=
  Real.sqrt_nonneg _
end Auto
