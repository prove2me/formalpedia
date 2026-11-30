-- Prove2me | solution 1 for Auto.bigU_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:52:17.702382+00:00
-- url     : https://prove2.me/submissions/49ec45c9-105a-4ab0-a88c-8c783f55db03

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_78.hex_6a.Thm_Auto_integral_Kker_mul_eZ
public import Theorems.hex_76.hex_f5.Thm_Auto_continuous_Kker
public import Theorems.hex_12.hex_12.Thm_Auto_I_mul_bigVphase_eq
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {M : ℕ} (f : Fin M → α → ℂ) (s : ℕ) (x : α) :
    bigU f s x
      = ∫ θ in (0:ℝ)..1, Kker s θ * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) := by
  have hcont : ∀ i j : Fin M, Continuous fun θ : ℝ ↦
      Kker s θ * (-(((((i : ℤ) - (j : ℤ)).sign : ℝ)) : ℂ) *
        (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x)))) :=
    fun i j ↦ (continuous_Kker s).mul
      (continuous_const.mul ((continuous_eZ _).mul continuous_const))
  have hexp : ∀ θ : ℝ, Kker s θ * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ))
      = ∑ i : Fin M, ∑ j : Fin M, Kker s θ *
          (-(((((i : ℤ) - (j : ℤ)).sign : ℝ)) : ℂ) *
            (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x)))) := by
    intro θ
    rw [I_mul_bigVphase_eq, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hexp θ),
    intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin M)))
      (f := fun (i : Fin M) (θ : ℝ) ↦ ∑ j : Fin M, Kker s θ *
        (-(((((i : ℤ) - (j : ℤ)).sign : ℝ)) : ℂ) *
          (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x)))))
      (fun i _ ↦ (continuous_finsetSum _ fun j _ ↦ hcont i j).intervalIntegrable _ _)]
  rw [bigU]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin M)))
    (f := fun (j : Fin M) (θ : ℝ) ↦ Kker s θ *
      (-(((((i : ℤ) - (j : ℤ)).sign : ℝ)) : ℂ) *
        (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x)))))
    (fun j _ ↦ (hcont i j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull : ∀ θ : ℝ, Kker s θ *
      (-(((((i : ℤ) - (j : ℤ)).sign : ℝ)) : ℂ) *
        (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))))
      = ((-(((((i : ℤ) - (j : ℤ)).sign : ℝ)) : ℂ)) * (f i x * conj (f j x))) *
          (Kker s θ * eZ ((i : ℤ) - (j : ℤ)) θ) := fun θ ↦ by ring
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hpull θ),
    intervalIntegral.integral_const_mul, integral_Kker_mul_eZ]
  push_cast
  rw [neg_sub]
  have hpow : (0:ℝ) < ((2:ℝ)⁻¹) ^ s := by positivity
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]
    push_cast
    ring
  · have hz : psi (((2:ℝ)⁻¹) ^ s * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))) = 0 := by
      refine psi_eq_zero_of_lt_half ?_
      have : ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) = 0 := by
        rw [h]
        ring
      rw [this, mul_zero]
      norm_num
    rw [hz]
    simp
  · have hz : psi (((2:ℝ)⁻¹) ^ s * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))) = 0 := by
      refine psi_eq_zero_of_lt_half ?_
      have hlt : ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) < 0 := by
        have : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast h
        linarith
      nlinarith [hpow]
    rw [hz]
    simp
end Auto
