-- Prove2me | solution 1 for NUS.Bernoulli.expect_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:41:22.669901+00:00
-- url     : https://prove2.me/submissions/418aabb9-bf50-44a5-b4cc-7571ab45cbcb

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_a0.hex_b1.Thm_NUS_Bernoulli_wt_nonneg

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {F G : (ι → Bool) → ℝ}
    (h : ∀ ω, F ω ≤ G ω) : expect θ F ≤ expect θ G :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (wt_nonneg hθ0 hθ1 ω)
end NUS.Bernoulli
