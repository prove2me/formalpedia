-- Prove2me | solution 1 for Auto.sum_normSq_mul_normSq_signedSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:49:16.218909+00:00
-- url     : https://prove2.me/submissions/715551ae-20cb-4331-8061-ad3d3109a661

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_26.hex_ca.Thm_Auto_sq_sqFun
public import Theorems.hex_f2.hex_48.Thm_Auto_normSq_signedSum_le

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
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    (∑ m, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2)
      ≤ hilbertKernelL1 N * (sqFun f x ^ 2 *
          ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) := by
  have hstep : ∀ m : Fin N, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2
      ≤ ‖f m x‖ ^ 2 * (hilbertKernelL1 N *
          ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) := by
    intro m
    exact mul_le_mul_of_nonneg_left (normSq_signedSum_le f m x) (by positivity)
  calc (∑ m, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2)
      ≤ ∑ m, ‖f m x‖ ^ 2 * (hilbertKernelL1 N *
          ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) :=
        Finset.sum_le_sum fun m _ ↦ hstep m
    _ = hilbertKernelL1 N * (sqFun f x ^ 2 *
          ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) := by
        rw [← Finset.sum_mul, sq_sqFun]
        ring
end Auto
