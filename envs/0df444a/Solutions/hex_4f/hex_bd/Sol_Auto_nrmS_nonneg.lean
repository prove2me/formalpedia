-- Prove2me | solution 1 for Auto.nrmS_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:55:02.170176+00:00
-- url     : https://prove2.me/submissions/111224bc-a96c-4813-875d-2fcfd7cb0216

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_50.hex_1b.Thm_Auto_pow4S_nonneg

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
theorem _root_.solution {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) : 0 ≤ nrmS μ f :=
  Real.rpow_nonneg (pow4S_nonneg _ _) _
end Auto
