-- Prove2me | solution 1 for AbcLean.Goal.abc_finite
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-19T15:49:20.583346+00:00
-- url     : https://prove2.me/submissions/0b52c8b9-5400-4c0e-b856-ed5851f1761f

import Mathlib
import Definitions.hex_ea.hex_79.Def_radicalDM
import Theorems.hex_65.hex_ff.Thm_ABC_finiteness_form_from_atg

open UniqueFactorizationMonoid

/-!
Reduction of AbcLean.Goal.abc_finite (bf203c3f) to the Proved card ABC.finiteness_form_from_atg
(65ff3636). Our exceptional set is a subset of the donor's: from a + b = c and gcd(a,b) = 1 we
get c > 0 and gcd(a,c) = gcd(b,c) = 1, and the two radicals are the same product of primes.
-/

theorem solution :
  ∀ {ε : ℝ} (hε : 0 < ε),
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c}.Finite := by
  intro ε hε
  refine (ABC.finiteness_form_from_atg ε hε).subset ?_
  rintro ⟨a, b, c⟩ hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  obtain ⟨ha, hb, hcop, hsum, hlt⟩ := hx
  have hc : 0 < c := by omega
  have hac : Nat.Coprime a c := by
    rw [← hsum, Nat.add_comm]
    exact (Nat.coprime_add_self_right).mpr hcop
  have hbc : Nat.Coprime b c := by
    rw [← hsum]
    exact (Nat.coprime_add_self_right).mpr (Nat.coprime_comm.mp hcop)
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hcop
    · exact hac
    · exact hcop.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  have hrad : UniqueFactorizationMonoid.radical (a * b * c) = radicalDM (a * b * c) := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  exact ⟨ha, hb, hc, hpair, hsum, by rw [hrad] at hlt; exact hlt⟩
