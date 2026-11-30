-- Prove2me | solution 1 for NUS.Bernoulli.wt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:24:08.420237+00:00
-- url     : https://prove2.me/submissions/14edb7b2-3bb0-4c07-bca3-95f71d45d801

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
omit [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ω : ι → Bool) : 0 ≤ wt θ ω :=
  Finset.prod_nonneg fun t _ => by
    by_cases h : ω t <;> simp [h] <;> linarith
end NUS.Bernoulli
