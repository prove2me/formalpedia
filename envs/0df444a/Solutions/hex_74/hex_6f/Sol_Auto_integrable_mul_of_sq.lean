-- Prove2me | solution 1 for Auto.integrable_mul_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:08:48.31164+00:00
-- url     : https://prove2.me/submissions/09886196-7575-488e-8dd0-58da9d68d9cd

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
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
theorem _root_.solution {μ : Measure α} {u v : α → ℝ}
    (hu : Integrable (fun x ↦ u x ^ 2) μ) (hv : Integrable (fun x ↦ v x ^ 2) μ)
    (hm : AEStronglyMeasurable (fun x ↦ u x * v x) μ) :
    Integrable (fun x ↦ u x * v x) μ := by
  refine Integrable.mono' ((hu.add hv).const_mul (1/2)) hm
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (u x - v x), sq_nonneg (u x + v x)]
end Auto
