-- Prove2me | solution 1 for NUS.Bernoulli.expect_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:23:57.069632+00:00
-- url     : https://prove2.me/submissions/bec9cd3f-3c4d-457c-a8cc-6f1db93d0628

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ : ℝ) (F G : (ι → Bool) → ℝ) :
    expect θ (fun ω => F ω + G ω) = expect θ F + expect θ G := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => mul_add _ _ _
end NUS.Bernoulli
