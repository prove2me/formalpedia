-- Prove2me | solution 3 for abc_conjecture
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T08:10:36.620485+00:00
-- url     : https://prove2.me/submissions/e9a9d1df-aa17-4cbd-8145-6aa2578c4df7

import Mathlib
import Theorems.hex_51.hex_74.Thm_OAI_NumberTheory_ABC_abc

open scoped BigOperators

/-!
`abc_conjecture` (b653a16c) reduced to the proved platform theorem
`OAI.NumberTheory.ABC.abc` (51745373).

An abc triple of the target statement (three pairwise coprimality conjuncts, strict
inequality `c > rad(abc)^(1+ε)`) is an element of the OAI set (set-pairwise coprimality,
inequality `rad(abc)^(1+ε) < c`), because the three `Nat.Coprime` conjuncts give
set-pairwise coprimality on `{a, b, c}` and the two radicals are the same finite product.
-/

/-- Squarefree kernel, definitionally the target's `radical`. -/
noncomputable def abcRadN (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma pairwise_of_three {a b c : ℕ} (hab : Nat.Coprime a b) (hbc : Nat.Coprime b c)
    (hac : Nat.Coprime a c) : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact hab.symm
  · exact absurd rfl hxy
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl hxy

theorem solution :
    ∀ ε : ℝ, 0 < ε →
      Set.Finite {abc : ℕ × ℕ × ℕ |
        let a := abc.1; let b := abc.2.1; let c := abc.2.2
        0 < a ∧ 0 < b ∧ 0 < c ∧
        Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
        a + b = c ∧
        (c : ℝ) > (abcRadN (a * b * c) : ℝ) ^ (1 + ε)} := by
  intro ε hε
  refine (OAI.NumberTheory.ABC.abc ε hε).subset ?_
  rintro ⟨a, b, c⟩ hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  obtain ⟨ha, hb, hc, hab, hbc, hac, hsum, hlt⟩ := hx
  have hrad : OAI.NumberTheory.ABC.radical (a * b * c) = abcRadN (a * b * c) := by
    simp [OAI.NumberTheory.ABC.radical, abcRadN]
  exact ⟨ha, hb, hc, pairwise_of_three hab hbc hac, hsum, by rw [hrad]; exact hlt⟩
