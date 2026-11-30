-- Prove2me | solution 1 for Auto.nrm4_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:26:58.612234+00:00
-- url     : https://prove2.me/submissions/520fc49a-090f-42d4-8e52-a02abd20ca0d

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_56.hex_1b.Thm_Auto_pow4_nonneg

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
theorem _root_.solution (μ : Measure α) (g : α → ℂ) : nrm4 μ g ^ 4 = pow4 μ g := by
  rw [nrm4, ← Real.rpow_natCast (pow4 μ g ^ ((1:ℝ)/4)) 4, ← Real.rpow_mul (pow4_nonneg _ _)]
  norm_num
end Auto
