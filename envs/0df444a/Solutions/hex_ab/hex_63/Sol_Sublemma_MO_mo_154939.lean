-- Prove2me | solution 1 for Sublemma.MO.mo_154939
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:46:47.018125+00:00
-- url     : https://prove2.me/submissions/7b6c19ab-59fa-4333-80d2-06d4c6074e62

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution :
    (∀ k : ℕ, Odd k → ∀ σ c₁ c₂ : Equiv.Perm (Fin (2 * k)),
      σ.cycleType = Multiset.replicate k 2 → c₁.cycleType = {2 * k} →
      c₂.cycleType = {2 * k} → c₁ * c₂ ≠ σ) ∧
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
      p.1.cycleType = {4} ∧ p.2.cycleType = {4} ∧
        p.1 * p.2 = Equiv.swap 0 1 * Equiv.swap 2 3)).card = 2 := by
  constructor
  · intro k hk σ c₁ c₂ hσ h1 h2 h
    have s1 : Equiv.Perm.sign c₁ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, h1]
      have : Odd (2 * k + 1) := ⟨k, rfl⟩
      simpa using this.neg_one_pow
    have s2 : Equiv.Perm.sign c₂ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, h2]
      have : Odd (2 * k + 1) := ⟨k, rfl⟩
      simpa using this.neg_one_pow
    have s3 : Equiv.Perm.sign σ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hσ]
      have : Odd (k * 2 + k) := by
        rcases hk with ⟨m, rfl⟩
        exact ⟨3 * m + 1, by ring⟩
      simpa using this.neg_one_pow
    have := congrArg Equiv.Perm.sign h
    rw [map_mul, s1, s2, s3] at this
    revert this
    decide
  · decide +kernel
