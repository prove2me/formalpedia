-- Prove2me | solution 1 for Auto.nrm2_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:16:22.285132+00:00
-- url     : https://prove2.me/submissions/c844f696-1971-455e-b1ef-736bed399cea

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_dc.hex_10.Thm_Auto_nrm2_nonneg
public import Theorems.hex_c8.hex_6d.Thm_Auto_nrm2_sq
public import Theorems.hex_66.hex_f5.Thm_Auto_nrm2_le_of_sq_le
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
theorem _root_.solution {μ : Measure α} {a b : α → ℝ} (hb : Integrable (fun x ↦ b x ^ 2) μ)
    (h : ∀ x, |a x| ≤ b x) : nrm2 μ a ≤ nrm2 μ b := by
  refine nrm2_le_of_sq_le (nrm2_nonneg μ b) ?_
  rw [nrm2_sq]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ sq_nonneg _) hb
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only []
  nlinarith [h x, abs_nonneg (a x), sq_abs (a x)]
end Auto
