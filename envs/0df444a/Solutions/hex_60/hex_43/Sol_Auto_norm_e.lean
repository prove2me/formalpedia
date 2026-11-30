-- Prove2me | solution 1 for Auto.norm_e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:50:24.062951+00:00
-- url     : https://prove2.me/submissions/8847806b-24cb-4241-8b34-00b6b7be9a3e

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
namespace Auto
theorem _root_.solution (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, mul_assoc, Complex.norm_exp]
end Auto
