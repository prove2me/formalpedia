-- Prove2me | solution 1 for ClassNumberFormula.eq_sum_chi_of_multiplicative_local
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T19:19:23.452692+00:00
-- url     : https://prove2.me/submissions/b5c9aaf1-65ef-4c6c-ba52-2ca9d4ad6d20

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField Finset

theorem solution
    (χ : ℕ → ℂ) (a : ℕ → ℂ)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → a (m * n) = a m * a n)
    (hχmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n →
      (∑ d ∈ (m * n).divisors, χ d) = (∑ d ∈ m.divisors, χ d) * (∑ d ∈ n.divisors, χ d))
    (hloc : ∀ (p : ℕ), p.Prime → ∀ k : ℕ, a (p ^ k) = ∑ j ∈ Finset.range (k + 1), χ (p ^ j))
    (hχloc : ∀ (p : ℕ), p.Prime → ∀ k : ℕ,
      ∑ d ∈ (p ^ k).divisors, χ d = ∑ j ∈ Finset.range (k + 1), χ (p ^ j))
    {n : ℕ} (hn : n ≠ 0) :
    a n = ∑ d ∈ n.divisors, χ d := by
  revert hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro h
    exact absurd rfl h
  | one =>
    intro _
    simpa using (hloc 2 Nat.prime_two 0).trans (hχloc 2 Nat.prime_two 0).symm
  | prime_pow p k hp hk =>
    intro _
    rw [hloc p hp k, hχloc p hp k]
  | coprime x y hx1 hy1 hxy ihx ihy =>
    intro _
    have hx : x ≠ 0 := by omega
    have hy : y ≠ 0 := by omega
    rw [hmul hx hy hxy, hχmul hx hy hxy, ihx hx, ihy hy]
