-- Prove2me | solution 1 for Auto.page9_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:04:13.940126+00:00
-- url     : https://prove2.me/submissions/d38de77f-8f74-4302-9006-167eab861c96

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
public import Theorems.hex_d5.hex_02.Thm_Auto_integral_kernel_mul_im
public import Theorems.hex_d0.hex_62.Thm_Auto_natAbs_sub_lt
public import Theorems.hex_d1.hex_8e.Thm_Auto_inner_bigH_bigVphase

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
    (∫ θ in (0:ℝ)..1, hilbertKernel N θ * ∫ x, bigH f x * bigVphase f θ x ∂μ)
      = ∑ i : Fin N, ∑ j : Fin N, ((((i : ℤ) - (j : ℤ)).sign : ℝ)) ^ 2 *
          (∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).re := by
  have hcont : ∀ i j : Fin N, Continuous fun θ : ℝ ↦ hilbertKernel N θ *
      (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
        (eZ ((i : ℤ) - (j : ℤ)) θ *
          ∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).im) :=
    fun i j ↦ (continuous_hilbertKernel N).mul (continuous_const.mul
      (Complex.continuous_im.comp ((continuous_eZ _).mul continuous_const)))
  have h1 : ∀ θ : ℝ, hilbertKernel N θ * (∫ x, bigH f x * bigVphase f θ x ∂μ)
      = ∑ i : Fin N, ∑ j : Fin N, hilbertKernel N θ *
          (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
            (eZ ((i : ℤ) - (j : ℤ)) θ *
              ∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).im) := by
    intro θ
    rw [inner_bigH_bigVphase hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ),
    intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
      (f := fun (i : Fin N) (θ : ℝ) ↦ ∑ j : Fin N, hilbertKernel N θ *
        (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
          (eZ ((i : ℤ) - (j : ℤ)) θ *
            ∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).im))
      (fun i _ ↦ (continuous_finsetSum _ fun j _ ↦ hcont i j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
    (f := fun (j : Fin N) (θ : ℝ) ↦ hilbertKernel N θ *
      (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
        (eZ ((i : ℤ) - (j : ℤ)) θ *
          ∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).im))
    (fun j _ ↦ (hcont i j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull : ∀ θ : ℝ, hilbertKernel N θ *
      (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
        (eZ ((i : ℤ) - (j : ℤ)) θ *
          ∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).im)
      = -(((i : ℤ) - (j : ℤ)).sign : ℝ) * (hilbertKernel N θ *
          (eZ ((i : ℤ) - (j : ℤ)) θ *
            ∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).im) := fun θ ↦ by ring
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hpull θ),
    intervalIntegral.integral_const_mul,
    integral_kernel_mul_im N _ (natAbs_sub_lt i j)]
  ring
end Auto
