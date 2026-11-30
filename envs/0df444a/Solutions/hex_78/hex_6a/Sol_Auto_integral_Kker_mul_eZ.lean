-- Prove2me | solution 1 for Auto.integral_Kker_mul_eZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:45:56.833337+00:00
-- url     : https://prove2.me/submissions/feee7117-e0ff-4233-aea6-add7c5372706

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_eb.hex_41.Thm_Auto_psiCoeff_eq_zero_of_notMem
public import Theorems.hex_0a.hex_38.Thm_Auto_Kker_eq_finsum
public import Theorems.hex_0f.hex_87.Thm_Auto_eZ_add
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_23.hex_44.Thm_Auto_integral_eZ
public import Theorems.hex_1c.hex_2a.Thm_Auto_intervalIntegrable_eZ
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
namespace Auto
theorem _root_.solution (s : ℕ) (m : ℤ) :
    (∫ θ in (0:ℝ)..1, Kker s θ * eZ m θ) = (psi (((2:ℝ)⁻¹) ^ s * (-m : ℤ)) : ℂ) := by
  have hexp : ∀ θ : ℝ, Kker s θ * eZ m θ
      = ∑ n ∈ Finset.Icc (⌊(2:ℝ) ^ s / 2⌋) (⌈(2:ℝ) ^ s * 2⌉),
          (psi (((2:ℝ)⁻¹) ^ s * n) : ℂ) * eZ (n + m) θ := by
    intro θ
    rw [Kker_eq_finsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, eZ_add]
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hexp θ),
    intervalIntegral.integral_finsetSum
      (f := fun (n : ℤ) (θ : ℝ) ↦ (psi (((2:ℝ)⁻¹) ^ s * n) : ℂ) * eZ (n + m) θ)
      (fun n _ ↦ (intervalIntegrable_eZ (n + m) 0 1).const_mul _)]
  have hterm : ∀ n ∈ Finset.Icc (⌊(2:ℝ) ^ s / 2⌋) (⌈(2:ℝ) ^ s * 2⌉),
      (∫ θ in (0:ℝ)..1, (psi (((2:ℝ)⁻¹) ^ s * n) : ℂ) * eZ (n + m) θ)
        = if n = -m then (psi (((2:ℝ)⁻¹) ^ s * (-m : ℤ)) : ℂ) else 0 := by
    intro n _
    rw [intervalIntegral.integral_const_mul, integral_eZ]
    by_cases h : n = -m
    · subst h
      rw [if_pos (by omega), if_pos rfl, mul_one]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : (-m) ∈ Finset.Icc (⌊(2:ℝ) ^ s / 2⌋) (⌈(2:ℝ) ^ s * 2⌉)
  · rw [Finset.sum_ite_eq' (Finset.Icc (⌊(2:ℝ) ^ s / 2⌋) (⌈(2:ℝ) ^ s * 2⌉)) (-m)
      (fun _ ↦ (psi (((2:ℝ)⁻¹) ^ s * (-m : ℤ)) : ℂ)), if_pos hmem]
  · rw [Finset.sum_eq_zero fun n hn ↦ if_neg (by rintro rfl; exact hmem hn),
      psiCoeff_eq_zero_of_notMem s (by simpa using hmem), Complex.ofReal_zero]
end Auto
