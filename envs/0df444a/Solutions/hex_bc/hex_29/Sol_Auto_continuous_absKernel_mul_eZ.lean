-- Prove2me | solution 1 for Auto.continuous_absKernel_mul_eZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:33:51.440287+00:00
-- url     : https://prove2.me/submissions/0465813b-0ecd-48fa-be4a-0ac1046fac62

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution (N : ℕ) (k : ℤ) :
    Continuous fun θ : ℝ ↦ ((|hilbertKernel N θ| : ℝ) : ℂ) * eZ k θ :=
  (Complex.continuous_ofReal.comp ((continuous_hilbertKernel N).abs)).mul (continuous_eZ k)
end Auto
