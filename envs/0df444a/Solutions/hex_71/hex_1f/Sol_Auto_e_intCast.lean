-- Prove2me | solution 1 for Auto.e_intCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:09:34.449169+00:00
-- url     : https://prove2.me/submissions/9c600e5d-cd4a-4919-8e77-b275872a01fb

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
namespace Auto
theorem _root_.solution (k : ℤ) : e k = 1 := by
  have : (2 * ↑π * I * (k : ℝ)) = (k : ℂ) * (2 * ↑π * I) := by push_cast; ring
  rw [e, this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
end Auto
