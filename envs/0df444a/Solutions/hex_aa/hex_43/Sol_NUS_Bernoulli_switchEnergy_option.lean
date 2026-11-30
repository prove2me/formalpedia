-- Prove2me | solution 1 for NUS.Bernoulli.switchEnergy_option
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:41:17.044903+00:00
-- url     : https://prove2.me/submissions/58453f97-d01c-473a-8705-9877aea72aa6

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_d5.hex_cf.Thm_NUS_Bernoulli_update_optionOutcome_none
import Theorems.hex_5a.hex_e0.Thm_NUS_Bernoulli_update_optionOutcome_some
import Theorems.hex_8f.hex_7a.Thm_NUS_Bernoulli_expect_option
import Theorems.hex_99.hex_1b.Thm_NUS_Bernoulli_expect_add

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {i : Type*} [Fintype i] [DecidableEq i] [DecidableEq (Option i)]
    (θ : ℝ) (F : (Option i → Bool) → ℝ) :
    expect θ (fun ω => ∑ t, (F ω - F (Function.update ω t false)) ^ 2) =
      θ * expect θ (fun a : i → Bool =>
        (F (optionOutcome true a) - F (optionOutcome false a)) ^ 2)
      + θ * expect θ (fun a : i → Bool => ∑ t,
        (F (optionOutcome true a) -
          F (optionOutcome true (Function.update a t false))) ^ 2)
      + (1 - θ) * expect θ (fun a : i → Bool => ∑ t,
        (F (optionOutcome false a) -
          F (optionOutcome false (Function.update a t false))) ^ 2) := by
  rw [expect_option]
  have htrue : (fun a : i → Bool => ∑ t : Option i,
        (F (optionOutcome true a) -
          F (Function.update (optionOutcome true a) t false)) ^ 2) =
      (fun a => (F (optionOutcome true a) - F (optionOutcome false a)) ^ 2
        + ∑ t : i, (F (optionOutcome true a) -
          F (optionOutcome true (Function.update a t false))) ^ 2) := by
    funext a
    rw [Fintype.sum_option, update_optionOutcome_none]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [update_optionOutcome_some]
  have hfalse : (fun a : i → Bool => ∑ t : Option i,
        (F (optionOutcome false a) -
          F (Function.update (optionOutcome false a) t false)) ^ 2) =
      (fun a => ∑ t : i, (F (optionOutcome false a) -
        F (optionOutcome false (Function.update a t false))) ^ 2) := by
    funext a
    rw [Fintype.sum_option, update_optionOutcome_none]
    rw [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add]
    apply Finset.sum_congr rfl
    intro t ht
    rw [update_optionOutcome_some]
  rw [htrue, hfalse, expect_add]
  ring
end NUS.Bernoulli
