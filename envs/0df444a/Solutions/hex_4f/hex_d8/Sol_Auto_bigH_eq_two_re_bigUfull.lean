-- Prove2me | solution 1 for Auto.bigH_eq_two_re_bigUfull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:57:24.900329+00:00
-- url     : https://prove2.me/submissions/50c534b2-4fd2-4642-8d8b-2658d7b5f514

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_9b.hex_46.Thm_Auto_bigH_ofReal_eq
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
theorem _root_.solution {M : ℕ} (f : Fin M → α → ℂ) (x : α) :
    bigH f x = 2 * (bigUfull f x).re := by
  have hstep : conj (bigUfull f x)
      = ∑ i : Fin M, ∑ j : Fin M, conj (if i < j then f i x * conj (f j x) else 0) := by
    rw [bigUfull, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_sum (starRingEnd ℂ) _ _
  have hconj : conj (bigUfull f x)
      = ∑ a : Fin M, ∑ b : Fin M, (if b < a then f a x * conj (f b x) else 0) := by
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : b < a
    · rw [if_pos h, if_pos h, map_mul, Complex.conj_conj]
      ring
    · rw [if_neg h, if_neg h, map_zero]
  have hkey : bigUfull f x + conj (bigUfull f x) = ((bigH f x : ℝ) : ℂ) := by
    rw [bigH_ofReal_eq, hconj, bigUfull, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy a b with h | h | h
    · rw [if_pos h, if_neg (asymm h), if_neg (ne_of_lt h)]
      ring
    · subst h
      simp
    · rw [if_neg (asymm h), if_pos h, if_neg (Ne.symm (ne_of_lt h))]
      ring
  have hre : bigUfull f x + conj (bigUfull f x) = ((2 * (bigUfull f x).re : ℝ) : ℂ) :=
    Complex.add_conj _
  rw [hre] at hkey
  exact (Complex.ofReal_inj.mp hkey).symm
end Auto
