-- Prove2me | solution 1 for Auto.nrm4_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:21:53.21305+00:00
-- url     : https://prove2.me/submissions/9fa37eb0-333b-4475-a1fd-a8f4b1cfada2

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
theorem _root_.solution (μ : Measure α) (g : α → ℂ) : 0 ≤ nrm4 μ g := Real.rpow_nonneg (pow4_nonneg _ _) _
end Auto
