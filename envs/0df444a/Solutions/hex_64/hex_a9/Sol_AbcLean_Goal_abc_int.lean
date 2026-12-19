-- Prove2me | solution 1 for AbcLean.Goal.abc_int
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-19T15:47:41.333454+00:00
-- url     : https://prove2.me/submissions/712650d8-5f1b-496e-aee1-a4997c2b32a5

import Mathlib
import Definitions.hex_0c.hex_f1.Def_ABC_Statements
import Theorems.hex_df.hex_cf.Thm_IutABC_abc_conjecture
import Theorems.hex_32.hex_d0.Thm_IutABC_classicalABC_iff_int

open UniqueFactorizationMonoid

/-!
Reduction of AbcLean.Goal.abc_int (64a9b8d8) to the Proved cards IutABC.abc_conjecture (dfcf53ab)
and IutABC.classicalABC_iff_int (32d00be6). The symmetric integer form is applied to (a, b, -c),
and the radical of a * b * (-c) is the radical of a * b * c.
-/

theorem solution :
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c →
      (max |a| (max |b| |c|) : ℤ) ≤ K * (radical (a * b * c) : ℤ) ^ (1 + ε) := by
  intro ε hε
  have hInt : IutABC.ClassicalABCInt := IutABC.classicalABC_iff_int.mp IutABC.abc_conjecture
  obtain ⟨C, hC⟩ := hInt ε hε
  refine ⟨C, ?_⟩
  intro a b c ha hb hc hcop hsum
  have h := hC a b (-c) ha hb (by omega) hcop (by omega)
  have habs : |(-c : ℤ)| = |c| := abs_neg c
  have hrad : radical (a * b * -c) = radical (a * b * c) := by
    rw [Int.radical_eq_prod_primeFactors, Int.radical_eq_prod_primeFactors]
    simp [Int.natAbs_mul, Int.natAbs_neg]
  rw [habs, hrad] at h
  exact h
