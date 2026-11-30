-- Prove2me | solution 1 for NUS.Bernoulli.var_eq_expect_sq_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:25:01.26419+00:00
-- url     : https://prove2.me/submissions/1ab16936-0e36-456a-b703-932650fb7154

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_c7.hex_88.Thm_NUS_Bernoulli_sum_wt

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ : ℝ) (F : (ι → Bool) → ℝ) :
    var θ F = expect θ (fun ω => (F ω) ^ 2) - (expect θ F) ^ 2 := by
  unfold var expect
  have hpoint : ∀ ω : ι → Bool,
      wt θ ω * (F ω - ∑ ω, wt θ ω * F ω) ^ 2 =
      wt θ ω * F ω ^ 2
        - 2 * (∑ ω, wt θ ω * F ω) * (wt θ ω * F ω)
        + (∑ ω, wt θ ω * F ω) ^ 2 * wt θ ω := by
    intro ω
    ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_wt]
  ring
end NUS.Bernoulli
