-- Prove2me | solution 1 for NUS.exists_large_retained
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:16:21.452301+00:00
-- url     : https://prove2.me/submissions/9c57aa7e-2997-453b-be92-726f6bfccef6

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_48.hex_20.Thm_NUS_Bernoulli_expect_sum
import Theorems.hex_2c.hex_12.Thm_NUS_Bernoulli_exists_expect_le
import Theorems.hex_aa.hex_4d.Thm_NUS_Bernoulli_expect_cylinder
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace NUS
theorem _root_.solution (F : Finset (Configuration V)) :
    ∃ σ : V → Bool, F.card ≤ 8 * (retained F σ).card := by
  classical
  let Z : (V → Bool) → ℝ := fun σ => ((retained F σ).card : ℝ)
  have hZ : ∀ σ : V → Bool, Z σ = ∑ c ∈ F,
      if σ c.j = true ∧ ∀ v ∈ c.τ.toFinset, σ v = false then (1 : ℝ) else 0 := by
    intro σ
    simp only [Z, retained, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro c hc
    apply if_congr
    · simp only [Sym2.mem_toFinset]
    · rfl
    · rfl
  have hterm : ∀ c : Configuration V,
      (1 / 8 : ℝ) ≤ Bernoulli.expect (1 / 2) (fun σ : V → Bool =>
        if σ c.j = true ∧ ∀ v ∈ c.τ.toFinset, σ v = false then (1 : ℝ) else 0) := by
    intro c
    have hd : Disjoint ({c.j} : Finset V) c.τ.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvj hvτ
      rw [Finset.mem_singleton] at hvj
      subst v
      exact c.not_mem (Sym2.mem_toFinset.mp hvτ)
    rw [show (fun σ : V → Bool =>
          if σ c.j = true ∧ ∀ v ∈ c.τ.toFinset, σ v = false then (1 : ℝ) else 0) =
        (fun σ => if (∀ i ∈ ({c.j} : Finset V), σ i = true) ∧
          (∀ i ∈ c.τ.toFinset, σ i = false) then (1 : ℝ) else 0) by
          funext σ; simp]
    rw [Bernoulli.expect_cylinder (1 / 2) {c.j} c.τ.toFinset hd]
    simp only [Finset.card_singleton, pow_one]
    have hc : c.τ.toFinset.card ≤ 2 := by
      rw [Sym2.card_toFinset]
      split <;> omega
    interval_cases hcard : c.τ.toFinset.card <;> norm_num
  have hEZ : (F.card : ℝ) / 8 ≤ Bernoulli.expect (1 / 2) Z := by
    rw [show Z = (fun σ : V → Bool => ∑ c ∈ F,
      if σ c.j = true ∧ ∀ v ∈ c.τ.toFinset, σ v = false then (1 : ℝ) else 0) from
        funext hZ]
    rw [Bernoulli.expect_sum]
    have hs : (∑ c ∈ F, (1 / 8 : ℝ)) ≤ ∑ c ∈ F,
        Bernoulli.expect (1 / 2) (fun σ : V → Bool =>
          if σ c.j = true ∧ ∀ v ∈ c.τ.toFinset, σ v = false then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun c _ => hterm c
    simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hs
  obtain ⟨σ, hσ⟩ := Bernoulli.exists_expect_le (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) Z
  refine ⟨σ, ?_⟩
  have hreal : (F.card : ℝ) ≤ 8 * ((retained F σ).card : ℝ) := by
    dsimp only [Z] at hσ
    linarith
  exact_mod_cast hreal
end NUS
