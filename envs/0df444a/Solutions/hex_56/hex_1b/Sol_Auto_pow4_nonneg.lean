-- Prove2me | solution 1 for Auto.pow4_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:48:06.752995+00:00
-- url     : https://prove2.me/submissions/f0cf18b8-e391-4ab7-b37c-303f2dc6b868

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
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution (μ : Measure α) (g : α → ℂ) : 0 ≤ pow4 μ g :=
  integral_nonneg fun x ↦ by positivity
end Auto
