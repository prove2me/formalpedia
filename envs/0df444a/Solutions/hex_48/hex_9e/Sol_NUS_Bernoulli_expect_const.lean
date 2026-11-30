-- Prove2me | solution 1 for NUS.Bernoulli.expect_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:51:21.451822+00:00
-- url     : https://prove2.me/submissions/b2db0973-8e3a-4224-b7f6-ad350d620bd8

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_c7.hex_88.Thm_NUS_Bernoulli_sum_wt

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ c : ℝ) : expect θ (fun _ : ι → Bool => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, sum_wt, one_mul]
end NUS.Bernoulli
