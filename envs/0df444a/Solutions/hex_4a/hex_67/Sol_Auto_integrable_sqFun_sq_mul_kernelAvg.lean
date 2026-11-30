-- Prove2me | solution 1 for Auto.integrable_sqFun_sq_mul_kernelAvg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:52:12.267134+00:00
-- url     : https://prove2.me/submissions/c20b4abd-cc94-4647-aad7-99bac2b8c539

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_7a.hex_e5.Thm_Auto_integral_weight_normSq_phaseSum
public import Theorems.hex_fc.hex_d5.Thm_Auto_integrable_sqFun_sq_mul_re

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
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    Integrable (fun x ↦ sqFun f x ^ 2 *
      ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) μ := by
  have h1 : ∀ x : α, sqFun f x ^ 2 *
      (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2)
      = ∑ n : Fin N, ∑ n' : Fin N, sqFun f x ^ 2 *
          (kernelMoment N ((n : ℤ) - (n' : ℤ)) * (f n x * conj (f n' x))).re := by
    intro x
    rw [integral_weight_normSq_phaseSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
  rw [funext h1]
  exact integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
    integrable_sqFun_sq_mul_re hf _ n n'
end Auto
