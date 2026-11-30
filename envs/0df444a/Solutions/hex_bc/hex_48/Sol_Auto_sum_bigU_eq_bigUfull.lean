-- Prove2me | solution 1 for Auto.sum_bigU_eq_bigUfull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:02:04.310973+00:00
-- url     : https://prove2.me/submissions/92106570-0c3a-4a35-bcdd-ec8e8fedd02f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_90.hex_b9.Thm_Auto_sum_psi_eq_one
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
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
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {M : ℕ} (f : Fin M → α → ℂ) {n : ℕ}
    (hMn : (M : ℝ) ≤ 2 ^ n) (x : α) :
    ∑ s ∈ Finset.range (n + 1), bigU f s x = bigUfull f x := by
  rw [bigUfull]
  simp only [bigU]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases hij : i < j
  · have hlt : (i : ℕ) < (j : ℕ) := hij
    have hk1 : 1 ≤ (j : ℕ) - (i : ℕ) := by omega
    have hkcast : ((j : ℤ) : ℝ) - ((i : ℤ) : ℝ) = ((((j : ℕ) - (i : ℕ) : ℕ)) : ℝ) := by
      rw [Nat.cast_sub hlt.le]
      push_cast
      ring
    have hkn : ((((j : ℕ) - (i : ℕ) : ℕ)) : ℝ) ≤ 2 ^ n := by
      have hkM : (j : ℕ) - (i : ℕ) < M := by omega
      have hlt' : ((((j : ℕ) - (i : ℕ) : ℕ)) : ℝ) < (M : ℝ) := by exact_mod_cast hkM
      linarith
    have hsum : (∑ s ∈ Finset.range (n + 1),
        psi (((2:ℝ)⁻¹) ^ s * (((j : ℤ) : ℝ) - ((i : ℤ) : ℝ)))) = 1 := by
      rw [Finset.sum_congr rfl fun s _ ↦ by rw [hkcast]]
      exact sum_psi_eq_one hk1 hkn
    rw [hsum]
    simp [hij]
  · have hji : (j : ℕ) ≤ (i : ℕ) := by
      rcases le_or_gt (j : ℕ) (i : ℕ) with h | h
      · exact h
      · exact absurd (show i < j from h) hij
    have hneg : ((j : ℤ) : ℝ) - ((i : ℤ) : ℝ) ≤ 0 := by
      have hc : ((j : ℤ) : ℝ) ≤ ((i : ℤ) : ℝ) := by exact_mod_cast hji
      linarith
    have hsum : (∑ s ∈ Finset.range (n + 1),
        psi (((2:ℝ)⁻¹) ^ s * (((j : ℤ) : ℝ) - ((i : ℤ) : ℝ)))) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ psi_eq_zero_of_lt_half ?_
      have hpow : (0:ℝ) < ((2:ℝ)⁻¹) ^ s := by positivity
      nlinarith
    rw [hsum]
    simp [hij]
end Auto
