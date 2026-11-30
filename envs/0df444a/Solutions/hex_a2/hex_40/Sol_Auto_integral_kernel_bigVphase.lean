-- Prove2me | solution 1 for Auto.integral_kernel_bigVphase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:51:41.487198+00:00
-- url     : https://prove2.me/submissions/ab13cdda-5233-434a-85db-a6eba89359e8

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
public import Theorems.hex_b1.hex_47.Thm_Auto_sum_sum_symForm
public import Theorems.hex_0d.hex_67.Thm_Auto_symForm_phaseFamily
public import Theorems.hex_d5.hex_02.Thm_Auto_integral_kernel_mul_im
public import Theorems.hex_5e.hex_a3.Thm_Auto_sign_sq_eq
public import Theorems.hex_77.hex_89.Thm_Auto_sum_offDiag_re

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
    (∫ θ in (0:ℝ)..1, hilbertKernel N θ * bigVphase f θ x)
      = ‖∑ n, f n x‖ ^ 2 - sqFun f x ^ 2 := by
  have hcont : ∀ i j : Fin N, Continuous fun θ : ℝ ↦ hilbertKernel N θ *
      (-(((i : ℤ) - (j : ℤ)).sign : ℝ)
        * (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im) :=
    fun i j ↦ (continuous_hilbertKernel N).mul (continuous_const.mul
      (Complex.continuous_im.comp ((continuous_eZ _).mul continuous_const)))
  have hcontsum : ∀ i : Fin N, Continuous fun θ : ℝ ↦ ∑ j : Fin N, hilbertKernel N θ *
      (-(((i : ℤ) - (j : ℤ)).sign : ℝ)
        * (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im) :=
    fun i ↦ continuous_finsetSum _ fun j _ ↦ hcont i j
  have h1 : ∀ θ : ℝ, hilbertKernel N θ * bigVphase f θ x
      = ∑ i : Fin N, ∑ j : Fin N, hilbertKernel N θ *
          (-(((i : ℤ) - (j : ℤ)).sign : ℝ)
            * (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im) := by
    intro θ
    rw [bigVphase, bigV, ← sum_sum_symForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [symForm_phaseFamily]
  rw [intervalIntegral.integral_congr (fun θ _ ↦ h1 θ),
    intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
      (f := fun (i : Fin N) (θ : ℝ) ↦ ∑ j : Fin N, hilbertKernel N θ *
        (-(((i : ℤ) - (j : ℤ)).sign : ℝ)
          * (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im))
      (fun i _ ↦ (hcontsum i).intervalIntegrable _ _)]
  rw [← sum_offDiag_re f x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
    (f := fun (j : Fin N) (θ : ℝ) ↦ hilbertKernel N θ *
      (-(((i : ℤ) - (j : ℤ)).sign : ℝ)
        * (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im))
    (fun j _ ↦ (hcont i j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hk : ((i : ℤ) - (j : ℤ)).natAbs < N := by
    have h1 : (i : ℕ) < N := i.isLt
    have h2 : (j : ℕ) < N := j.isLt
    omega
  have hpull : ∀ θ : ℝ, hilbertKernel N θ *
      (-(((i : ℤ) - (j : ℤ)).sign : ℝ)
        * (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im)
      = -(((i : ℤ) - (j : ℤ)).sign : ℝ) *
          (hilbertKernel N θ * (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im) :=
    fun θ ↦ by ring
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hpull θ),
    intervalIntegral.integral_const_mul,
    integral_kernel_mul_im N _ hk]
  rcases eq_or_ne i j with h | h
  · subst h
    rw [if_pos rfl, sub_self, Int.sign_zero]
    push_cast
    ring
  · have hs := sign_sq_eq i j
    rw [if_neg h] at hs
    rw [if_neg h]
    linear_combination ((f i x * conj (f j x)).re) * hs
end Auto
