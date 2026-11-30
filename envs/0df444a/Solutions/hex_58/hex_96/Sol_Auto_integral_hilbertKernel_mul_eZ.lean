-- Prove2me | solution 1 for Auto.integral_hilbertKernel_mul_eZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:05:39.208007+00:00
-- url     : https://prove2.me/submissions/9a019796-0959-4d95-b711-2848db8e8979

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_86.hex_74.Thm_Auto_e_add
public import Theorems.hex_1c.hex_2a.Thm_Auto_intervalIntegrable_eZ
public import Theorems.hex_23.hex_44.Thm_Auto_integral_eZ
public import Theorems.hex_64.hex_30.Thm_Auto_hilbertKernel_eq_sum_e
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (N : ℕ) (n : ℤ) (hn : n.natAbs < N) :
    (∫ θ in (0:ℝ)..1, (hilbertKernel N θ : ℂ) * eZ n θ) = -I * (n.sign : ℂ) := by
  -- rewrite the integrand as a finite sum of characters
  have key : ∀ θ : ℝ, (hilbertKernel N θ : ℂ) * eZ n θ
      = I * ∑ m ∈ Finset.Ico 1 N, (eZ ((m : ℤ) + n) θ - eZ (n - (m : ℤ)) θ) := by
    intro θ
    rw [hilbertKernel_eq_sum_e, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sub_mul]
    congr 1
    · rw [eZ, eZ, ← e_add]; congr 1; push_cast; ring
    · rw [eZ, eZ, ← e_add]; congr 1; push_cast; ring
  simp only [key]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (s := Finset.Ico 1 N)
      (f := fun (m : ℕ) (θ : ℝ) ↦ eZ ((m : ℤ) + n) θ - eZ (n - (m : ℤ)) θ)
      (fun m _ ↦ (intervalIntegrable_eZ ((m : ℤ) + n) 0 1).sub
        (intervalIntegrable_eZ (n - (m : ℤ)) 0 1))]
  have hterm : ∀ m ∈ Finset.Ico 1 N,
      (∫ θ in (0:ℝ)..1, (eZ ((m : ℤ) + n) θ - eZ (n - (m : ℤ)) θ))
        = (if (m : ℤ) + n = 0 then (1:ℂ) else 0) - (if n - (m : ℤ) = 0 then (1:ℂ) else 0) := by
    intro m _
    rw [intervalIntegral.integral_sub (intervalIntegrable_eZ _ 0 1)
      (intervalIntegrable_eZ _ 0 1), integral_eZ, integral_eZ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  -- the two indicator sums count `m = -n` and `m = n` respectively
  have hneg : (∑ m ∈ Finset.Ico 1 N, if (m : ℤ) + n = 0 then (1:ℂ) else 0)
      = if n < 0 then 1 else 0 := by
    by_cases h : n < 0
    · have hmem : n.natAbs ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, hn⟩
      rw [if_pos h,
        Finset.sum_eq_single_of_mem n.natAbs hmem (fun b _ hb ↦ if_neg (by omega)),
        if_pos (by omega)]
    · rw [if_neg h, Finset.sum_eq_zero]
      intro m hm
      have := (Finset.mem_Ico.mp hm).1
      exact if_neg (by omega)
  have hpos : (∑ m ∈ Finset.Ico 1 N, if n - (m : ℤ) = 0 then (1:ℂ) else 0)
      = if 0 < n then 1 else 0 := by
    by_cases h : 0 < n
    · have hmem : n.natAbs ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, hn⟩
      rw [if_pos h,
        Finset.sum_eq_single_of_mem n.natAbs hmem (fun b _ hb ↦ if_neg (by omega)),
        if_pos (by omega)]
    · rw [if_neg h, Finset.sum_eq_zero]
      intro m hm
      have := (Finset.mem_Ico.mp hm).1
      exact if_neg (by omega)
  rw [hneg, hpos]
  rcases lt_trichotomy n 0 with h | h | h
  · rw [if_pos h, if_neg (by omega), Int.sign_eq_neg_one_of_neg h]
    push_cast
    ring
  · subst h
    simp
  · rw [if_neg (by omega), if_pos h, Int.sign_eq_one_of_pos h]
    push_cast
    ring
end Auto
