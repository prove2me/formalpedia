-- Prove2me | solution 1 for NUS.mem_retained
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:48:31.849048+00:00
-- url     : https://prove2.me/submissions/7c5648d2-2378-44f4-a821-60cff7361bc4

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
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace NUS
theorem _root_.solution {F : Finset (Configuration V)} {σ : V → Bool}
    {c : Configuration V} :
    c ∈ retained F σ ↔ c ∈ F ∧ σ c.j = true ∧ ∀ v ∈ c.τ, σ v = false := by
  simp [retained]
end NUS
