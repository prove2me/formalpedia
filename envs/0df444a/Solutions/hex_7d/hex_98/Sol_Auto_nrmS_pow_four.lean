-- Prove2me | solution 1 for Auto.nrmS_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:24:17.166274+00:00
-- url     : https://prove2.me/submissions/c8e71b1d-5b56-4744-b852-02fc1b0a6007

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
theorem _root_.solution {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) : nrmS μ f ^ 4 = pow4S μ f := by
  rw [nrmS, ← Real.rpow_natCast (pow4S μ f ^ ((1:ℝ)/4)) 4, ← Real.rpow_mul (pow4S_nonneg _ _)]
  norm_num
end Auto
