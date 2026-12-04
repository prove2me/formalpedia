-- Prove2me | solution 1 for PiPower.large_prime_of_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:04:33.252998+00:00
-- url     : https://prove2.me/submissions/f2c6a068-33a6-4b7e-a98d-1aa1d5bffe32

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_25.hex_ae.Thm_PiPower_prime_support_bound

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (B : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-(1 + δ)) →
      ∃ r ∈ q.primeFactors, B < r := by
  let S := (Finset.range (B + 1)).filter Nat.Prime
  have hS : ∀ r ∈ S, Nat.Prime r := fun _ hr => (Finset.mem_filter.mp hr).2
  filter_upwards [prime_support_bound S hS δ hδ] with q hq
  intro p hp
  by_contra! hx
  have hs : q.primeFactors ⊆ S := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hx r hr)),
      Nat.prime_of_mem_primeFactors hr⟩
  have hh := hq hs p
  exact (not_lt_of_ge hp) hh
