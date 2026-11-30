-- Prove2me | solution 1 for Auto.interchange_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:59:44.174832+00:00
-- url     : https://prove2.me/submissions/9da2eb1e-f039-4dc9-bef7-5d4b49f138dd

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
public import Theorems.hex_61.hex_1c.Thm_Auto_integral_weight_mul_re
public import Theorems.hex_58.hex_c7.Thm_Auto_integral_sqFun_sq_normSq_phaseSum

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
    (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ)
      = ∑ n : Fin N, ∑ n' : Fin N,
          (kernelMoment N ((n : ℤ) - (n' : ℤ)) * bilinC μ f n n').re := by
  have hcont : ∀ n n' : Fin N, Continuous fun θ : ℝ ↦
      |hilbertKernel N θ| * (eZ ((n : ℤ) - (n' : ℤ)) θ * bilinC μ f n n').re :=
    fun n n' ↦ ((continuous_hilbertKernel N).abs).mul
      (Complex.continuous_re.comp ((continuous_eZ _).mul continuous_const))
  have hcontsum : ∀ n : Fin N, Continuous fun θ : ℝ ↦ ∑ n' : Fin N,
      |hilbertKernel N θ| * (eZ ((n : ℤ) - (n' : ℤ)) θ * bilinC μ f n n').re :=
    fun n ↦ continuous_finsetSum _ fun n' _ ↦ hcont n n'
  have h1 : ∀ θ : ℝ,
      |hilbertKernel N θ| * (∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ)
      = ∑ n : Fin N, ∑ n' : Fin N,
          |hilbertKernel N θ| * (eZ ((n : ℤ) - (n' : ℤ)) θ * bilinC μ f n n').re := by
    intro θ
    rw [integral_sqFun_sq_normSq_phaseSum hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
  rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ),
    intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
      (f := fun (n : Fin N) (θ : ℝ) ↦ ∑ n' : Fin N,
        |hilbertKernel N θ| * (eZ ((n : ℤ) - (n' : ℤ)) θ * bilinC μ f n n').re)
      (fun n _ ↦ (hcontsum n).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
    (f := fun (n' : Fin N) (θ : ℝ) ↦
      |hilbertKernel N θ| * (eZ ((n : ℤ) - (n' : ℤ)) θ * bilinC μ f n n').re)
    (fun n' _ ↦ (hcont n n').intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun n' _ ↦ integral_weight_mul_re N _ _
end Auto
