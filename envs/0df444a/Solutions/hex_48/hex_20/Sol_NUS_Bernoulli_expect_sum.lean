-- Prove2me | solution 1 for NUS.Bernoulli.expect_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:35:13.636157+00:00
-- url     : https://prove2.me/submissions/25597ac2-339d-46a0-a214-e1dc218f5820

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {κ : Type*} (θ : ℝ) (s : Finset κ) (F : κ → (ι → Bool) → ℝ) :
    expect θ (fun ω => ∑ k ∈ s, F k ω) = ∑ k ∈ s, expect θ (F k) := by
  unfold expect
  calc ∑ ω, wt θ ω * ∑ k ∈ s, F k ω
      = ∑ ω, ∑ k ∈ s, wt θ ω * F k ω :=
        Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
    _ = ∑ k ∈ s, ∑ ω, wt θ ω * F k ω := Finset.sum_comm
end NUS.Bernoulli
