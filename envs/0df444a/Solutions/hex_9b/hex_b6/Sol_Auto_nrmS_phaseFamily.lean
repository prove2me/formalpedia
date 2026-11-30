-- Prove2me | solution 1 for Auto.nrmS_phaseFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:56:39.383966+00:00
-- url     : https://prove2.me/submissions/9c872627-06f7-46f3-a971-6b35bcaacff5

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_88.hex_58.Thm_Auto_sqFun_phaseFamily
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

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
theorem _root_.solution {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (θ : ℝ) :
    nrmS μ (phaseFamily f θ) = nrmS μ f := by
  unfold nrmS pow4S
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only []
    rw [sqFun_phaseFamily])
end Auto
