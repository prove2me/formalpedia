-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_5_2_bezout
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:24:07.489952+00:00
-- url     : https://prove2.me/submissions/2dad0509-664d-4cbc-822b-21a52fe2af87

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

theorem solution (S : Finset ℤ) :
    (∃ u : ℤ → ℤ, ∑ c ∈ S, u c * c = S.gcd id) ∧ (∀ c ∈ S, S.gcd id ∣ c) := by
  refine ⟨?_, fun c hc => Finset.gcd_dvd hc⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨u, hu⟩ := ih
    rw [Finset.gcd_insert]
    have hb := Int.gcd_eq_gcd_ab a (S.gcd id)
    rw [Int.coe_gcd] at hb
    refine ⟨fun c => if c = a then Int.gcdA a (S.gcd id) else Int.gcdB a (S.gcd id) * u c, ?_⟩
    rw [sum_insert ha]; simp only [id_eq, if_true]; rw [hb]
    have : ∑ c ∈ S, (if c = a then Int.gcdA a (S.gcd id) else Int.gcdB a (S.gcd id) * u c) * c =
        Int.gcdB a (S.gcd id) * ∑ c ∈ S, u c * c := by
      rw [mul_sum]
      apply sum_congr rfl
      intro c hc
      have : c ≠ a := fun h => ha (h ▸ hc)
      rw [if_neg this]; ring
    rw [this, hu]; ring
