-- Prove2me | solution 1 for NUS.Bernoulli.expect_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:30:34.086832+00:00
-- url     : https://prove2.me/submissions/f83e01a9-9c20-4ee7-ac6c-fa91bdecfc30

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_a0.hex_b1.Thm_NUS_Bernoulli_wt_nonneg

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {F : (ι → Bool) → ℝ}
    (hF : ∀ ω, 0 ≤ F ω) : 0 ≤ expect θ F :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (wt_nonneg hθ0 hθ1 ω) (hF ω)
end NUS.Bernoulli
