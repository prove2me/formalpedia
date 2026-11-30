-- Prove2me | solution 1 for NUS.Bernoulli.efron_stein_option
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:50:32.522062+00:00
-- url     : https://prove2.me/submissions/d7a5192a-64e0-4b4a-8604-a9ddb521d613

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_e5.hex_01.Thm_NUS_Bernoulli_sq_expect_le_expect_sq
import Theorems.hex_7b.hex_a1.Thm_NUS_Bernoulli_expect_nonneg
import Theorems.hex_fe.hex_7f.Thm_NUS_Bernoulli_expect_sub
import Theorems.hex_d7.hex_25.Thm_NUS_Bernoulli_var_option
import Theorems.hex_aa.hex_43.Thm_NUS_Bernoulli_switchEnergy_option
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {i : Type*} [Fintype i] [DecidableEq i]
    [DecidableEq (Option i)]
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ih : ∀ G : (i → Bool) → ℝ,
      var θ G ≤ expect θ fun a => ∑ t, (G a - G (Function.update a t false)) ^ 2)
    (F : (Option i → Bool) → ℝ) :
    var θ F ≤ expect θ fun ω => ∑ t, (F ω - F (Function.update ω t false)) ^ 2 := by
  let F₁ : (i → Bool) → ℝ := fun a => F (optionOutcome true a)
  let F₀ : (i → Bool) → ℝ := fun a => F (optionOutcome false a)
  have hJ : (expect θ F₁ - expect θ F₀) ^ 2 ≤
      expect θ (fun a => (F₁ a - F₀ a) ^ 2) := by
    rw [← expect_sub]
    exact sq_expect_le_expect_sq hθ0 hθ1 (fun a => F₁ a - F₀ a)
  have hcoef : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 (by linarith)
  have hcross : θ * (1 - θ) * (expect θ F₁ - expect θ F₀) ^ 2 ≤
      θ * expect θ (fun a => (F₁ a - F₀ a) ^ 2) := by
    calc
      θ * (1 - θ) * (expect θ F₁ - expect θ F₀) ^ 2
          ≤ θ * (1 - θ) * expect θ (fun a => (F₁ a - F₀ a) ^ 2) :=
            mul_le_mul_of_nonneg_left hJ hcoef
      _ ≤ θ * expect θ (fun a => (F₁ a - F₀ a) ^ 2) := by
        have hE : 0 ≤ expect θ (fun a => (F₁ a - F₀ a) ^ 2) :=
          expect_nonneg hθ0 hθ1 fun a => sq_nonneg _
        calc
          θ * (1 - θ) * expect θ (fun a => (F₁ a - F₀ a) ^ 2) =
              (1 - θ) * (θ * expect θ (fun a => (F₁ a - F₀ a) ^ 2)) := by ring
          _ ≤ 1 * (θ * expect θ (fun a => (F₁ a - F₀ a) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hθ0 hE)
          _ = _ := one_mul _
  rw [var_option, switchEnergy_option]
  dsimp only [F₁, F₀] at hcross ⊢
  have h1 := ih (fun a => F (optionOutcome true a))
  have h0 := ih (fun a => F (optionOutcome false a))
  have hc1 : 0 ≤ θ := hθ0
  have hc0 : 0 ≤ 1 - θ := by linarith
  have hh1 := mul_le_mul_of_nonneg_left h1 hc1
  have hh0 := mul_le_mul_of_nonneg_left h0 hc0
  linarith
end NUS.Bernoulli
