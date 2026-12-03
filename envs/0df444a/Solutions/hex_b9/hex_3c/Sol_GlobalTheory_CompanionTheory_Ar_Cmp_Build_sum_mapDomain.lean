-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.Build.sum_mapDomain
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:08:38.318176+00:00
-- url     : https://prove2.me/submissions/69337658-fccc-4a7f-abbc-32f9eedd59f2

import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

open scoped BigOperators

theorem solution
    {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
    {κ : K → K'} {v : (Σ k, ι k) → Σ k, ι' k}
    (hv : ∀ p, (v p).1 = κ p.1)
    [DecidableEq K'] (m : (Σ k, ι k) →₀ ℕ) (k' : K') :
    ∑ i, (Finsupp.mapDomain v m) ⟨k', i⟩ =
      ∑ p : Σ k, ι k, if κ p.1 = k' then m p else 0 := by
  classical
  calc
    ∑ i, (Finsupp.mapDomain v m) ⟨k', i⟩ =
        ∑ q : Σ k, ι' k,
          if q.1 = k' then (Finsupp.mapDomain v m) q else 0 := by
      rw [Fintype.sum_sigma]
      symm
      refine (Finset.sum_eq_single k' ?_ ?_).trans ?_
      · intro k _ hk
        simp [hk]
      · simp
      · simp
    _ = (Finsupp.mapDomain v m).sum
        (fun q a => if q.1 = k' then a else 0) := by
      symm
      exact Finsupp.sum_fintype _ _ (by intro q; simp)
    _ = m.sum (fun p a => if (v p).1 = k' then a else 0) := by
      apply Finsupp.sum_mapDomain_index
      · intro q
        simp
      · intro q a b
        by_cases h : q.1 = k' <;> simp [h]
    _ = ∑ p : Σ k, ι k, if (v p).1 = k' then m p else 0 := by
      exact Finsupp.sum_fintype _ _ (by intro p; simp)
    _ = ∑ p : Σ k, ι k, if κ p.1 = k' then m p else 0 := by
      simp only [hv]
