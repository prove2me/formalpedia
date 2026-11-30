-- Prove2me | solution 1 for NUS.Bernoulli.expect_cylinder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:15:12.688043+00:00
-- url     : https://prove2.me/submissions/79763dbd-cb71-4183-85dd-c3d01741208c

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_03.hex_44.Thm_NUS_Bernoulli_expect_prod_comp
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ : ℝ) (S T : Finset ι) (hd : Disjoint S T) :
    expect θ (fun ω => if (∀ i ∈ S, ω i = true) ∧ (∀ i ∈ T, ω i = false) then (1 : ℝ) else 0)
      = θ ^ S.card * (1 - θ) ^ T.card := by
  have key : (fun ω : ι → Bool =>
        if (∀ i ∈ S, ω i = true) ∧ (∀ i ∈ T, ω i = false) then (1 : ℝ) else 0)
      = fun ω => ∏ t, (if t ∈ S then (if ω t then (1 : ℝ) else 0)
          else if t ∈ T then (if ω t then (0 : ℝ) else 1) else 1) := by
    funext ω
    by_cases h : (∀ i ∈ S, ω i = true) ∧ (∀ i ∈ T, ω i = false)
    · rw [if_pos h]
      refine (Finset.prod_eq_one fun t _ => ?_).symm
      by_cases hS : t ∈ S
      · simp [hS, h.1 t hS]
      · by_cases hT : t ∈ T
        · simp [hS, hT, h.2 t hT]
        · simp [hS, hT]
    · rw [if_neg h]
      push Not at h
      by_cases hA : ∀ i ∈ S, ω i = true
      · obtain ⟨i, hiT, hi⟩ := h hA
        simp only [ne_eq, Bool.not_eq_false] at hi
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        have hiS : i ∉ S := Finset.disjoint_right.mp hd hiT
        simp [hiS, hiT, hi]
      · push Not at hA
        obtain ⟨i, hiS, hi⟩ := hA
        simp only [ne_eq, Bool.not_eq_true] at hi
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        simp [hiS, hi]
  have h2 : ∀ t : ι, θ * (if t ∈ S then (if (true : Bool) then (1 : ℝ) else 0)
        else if t ∈ T then (if (true : Bool) then (0 : ℝ) else 1) else 1)
      + (1 - θ) * (if t ∈ S then (if (false : Bool) then (1 : ℝ) else 0)
        else if t ∈ T then (if (false : Bool) then (0 : ℝ) else 1) else 1)
      = (if t ∈ S then θ else if t ∈ T then 1 - θ else 1) := by
    intro t
    by_cases hS : t ∈ S
    · simp [hS]
    · by_cases hT : t ∈ T <;> simp [hS, hT]
  have h3 : (∏ t ∈ Finset.univ.filter (· ∈ S),
      (if t ∈ S then θ else if t ∈ T then 1 - θ else 1)) = θ ^ S.card := by
    rw [Finset.filter_univ_mem]
    rw [Finset.prod_congr rfl fun t ht => if_pos ht]
    exact Finset.prod_const θ
  have h4 : (∏ t ∈ Finset.univ.filter (fun t => ¬ t ∈ S),
      (if t ∈ S then θ else if t ∈ T then 1 - θ else 1)) = (1 - θ) ^ T.card := by
    rw [Finset.prod_congr rfl fun t ht => if_neg ((Finset.mem_filter.mp ht).2)]
    rw [Finset.prod_ite_mem]
    have hTsub : Finset.univ.filter (fun t => ¬ t ∈ S) ∩ T = T := by
      rw [Finset.inter_eq_right]
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.disjoint_right.mp hd hu⟩
    rw [hTsub]
    exact Finset.prod_const _
  rw [key]
  refine (expect_prod_comp θ (fun t b => if t ∈ S then (if b then (1 : ℝ) else 0)
      else if t ∈ T then (if b then (0 : ℝ) else 1) else 1)).trans ?_
  refine (Finset.prod_congr rfl fun t _ => h2 t).trans ?_
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S), h3, h4]
end NUS.Bernoulli
