-- Prove2me | solution 1 for NUS.Bernoulli.update_optionOutcome_some
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:20:38.452752+00:00
-- url     : https://prove2.me/submissions/6cab3681-6467-4fca-b197-9beb9b6dd5fb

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
theorem _root_.solution {i : Type*} [DecidableEq i] [DecidableEq (Option i)]
    (b : Bool) (a : i → Bool) (t : i) :
    Function.update (optionOutcome b a) (some t) false =
      optionOutcome b (Function.update a t false) := by
  funext u
  cases u <;> simp [Function.update, optionOutcome]
end NUS.Bernoulli
