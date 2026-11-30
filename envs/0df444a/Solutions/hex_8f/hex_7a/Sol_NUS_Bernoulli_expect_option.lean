-- Prove2me | solution 1 for NUS.Bernoulli.expect_option
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:22:22.83654+00:00
-- url     : https://prove2.me/submissions/eb4f5351-4713-4be9-9f20-bac1ad25478b

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {i : Type*} [Fintype i] [DecidableEq i] [DecidableEq (Option i)] (θ : ℝ)
    (F : (Option i → Bool) → ℝ) :
    expect θ F = θ * expect θ (fun a : i → Bool => F (optionOutcome true a))
      + (1 - θ) * expect θ (fun a : i → Bool => F (optionOutcome false a)) := by
  classical
  unfold expect wt
  rw [← Equiv.sum_comp (Equiv.piOptionEquivProd (β := fun _ => Bool)).symm
    (fun ω => (∏ t, if ω t then θ else 1 - θ) * F ω)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [piOptionEquivProd_symm_apply, Fintype.prod_option, optionOutcome_none,
    optionOutcome_some, if_true, Bool.false_eq_true, if_false]
  change (∑ a : i → Bool, (θ * ∏ t, if a t then θ else 1 - θ) *
      F (optionOutcome true a))
    + ∑ a : i → Bool, ((1 - θ) * ∏ t, if a t then θ else 1 - θ) *
      F (optionOutcome false a) = _
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro a ha <;> ring
end NUS.Bernoulli
