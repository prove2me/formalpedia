-- Prove2me | solution 4 for ABC_Conjecture
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T07:58:15.1884+00:00
-- url     : https://prove2.me/submissions/20e26cfb-aa59-4b57-a003-a655a0a64f15

import Mathlib
import Theorems.hex_51.hex_74.Thm_OAI_NumberTheory_ABC_abc

open scoped BigOperators

/-!
`ABC_Conjecture` (49b98bd9) reduced to the proved platform theorem
`OAI.NumberTheory.ABC.abc` (51745373).

The two finiteness assertions are identical except for the spelling of the radical:
`ABC_Conjecture`'s preamble uses `radicalDM n = ∏ p ∈ n.primeFactors, p`, while the OAI
statement uses `OAI.NumberTheory.ABC.radical n = n.primeFactors.prod id`.  Both unfold to the
same `Finset` product, so the target set is literally a subset of the OAI set.
-/

/-- Squarefree kernel, definitionally the target's `radicalDM`. -/
noncomputable def abcRadDM (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem solution (ε : ℝ) (hε : 0 < ε) :
    {abc : ℕ × ℕ × ℕ |
        0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
        ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
        abc.1 + abc.2.1 = abc.2.2 ∧
        (abcRadDM (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + ε) < abc.2.2}.Finite := by
  refine (OAI.NumberTheory.ABC.abc ε hε).subset ?_
  rintro ⟨a, b, c⟩ hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  obtain ⟨ha, hb, hc, hcop, hsum, hlt⟩ := hx
  have hrad : OAI.NumberTheory.ABC.radical (a * b * c) = abcRadDM (a * b * c) := by
    simp [OAI.NumberTheory.ABC.radical, abcRadDM]
  exact ⟨ha, hb, hc, hcop, hsum, by rw [hrad]; exact hlt⟩
