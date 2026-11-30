-- Prove2me | solution 1 for Auto.pow4S_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:48:08.418666+00:00
-- url     : https://prove2.me/submissions/b79c5e83-5fe5-429d-b5d2-8573b09277b7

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
theorem _root_.solution {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) : 0 ≤ pow4S μ f :=
  integral_nonneg fun x ↦ by positivity
end Auto
