-- Prove2me | solution 1 for PvsNP.weighted_miss_contracts
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:56:06.238646+00:00
-- url     : https://prove2.me/submissions/ce038b90-e413-4a51-bb2a-4dcf74fa3cb6

import Mathlib

set_option autoImplicit false

theorem solution {C : Type*}
    (candidates : Finset C) (before after : C → ℕ)
    (penalized : C → Prop) [DecidablePred penalized]
    (decrease : ∀ c ∈ candidates, after c ≤ before c)
    (halve : ∀ c ∈ candidates, penalized c → 2 * after c ≤ before c)
    (mass : ∑ c ∈ candidates, before c ≤
      5 * ∑ c ∈ candidates, if penalized c then before c else 0) :
    10 * (∑ c ∈ candidates, after c) ≤ 9 * (∑ c ∈ candidates, before c) := by
  have perCandidate (c : C) (present : c ∈ candidates) :
      2 * after c + (if penalized c then before c else 0) ≤ 2 * before c := by
    by_cases hit : penalized c
    · have half := halve c present hit
      simp only [if_pos hit]
      omega
    · have mono := decrease c present
      simp only [if_neg hit, add_zero]
      omega
  have total := Finset.sum_le_sum perCandidate
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  omega

#print axioms solution
