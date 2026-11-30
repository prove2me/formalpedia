-- Prove2me | solution 1 for PvsNP.projected_counterexamples_exclude_fit
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T01:11:11.680584+00:00
-- url     : https://prove2.me/submissions/ea66ad88-6990-4353-94ad-79bb92953ada

import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace PvsNP

/-- If every purported support missing a fresh coordinate has an earlier
negative observation in the pending point's projected fiber, then a
fitting function with no more coordinates than the fresh set uses exactly
those fresh coordinates. -/
theorem fitted_projection_support_eq_fresh {Coordinate : Type} [DecidableEq Coordinate]
    (fresh support : Finset Coordinate) (history : Finset (Coordinate → Bool))
    (pending : Coordinate → Bool) (label evaluate : (Coordinate → Bool) → Bool)
    (sizeBound : support.card ≤ fresh.card)
    (depends : ∀ x y, (∀ i ∈ support, x i = y i) → evaluate x = evaluate y)
    (accepts : evaluate pending = true)
    (consistency : ∀ x ∈ history, evaluate x = label x)
    (covers : ∀ f ∈ fresh, f ∉ support →
      ∃ x ∈ history, label x = false ∧ ∀ i ∈ support, x i = pending i) :
    support = fresh := by
  have allFresh : fresh ⊆ support := by
    intro f inFresh
    by_contra absent
    obtain ⟨x, earlier, negative, same⟩ := covers f inFresh absent
    have yes := (depends x pending same).trans accepts
    have no := (consistency x earlier).trans negative
    rw [yes] at no
    contradiction
  exact (Finset.eq_of_subset_of_card_le allFresh sizeBound).symm

end PvsNP

theorem solution {Coordinate : Type} [DecidableEq Coordinate]
    (fresh support : Finset Coordinate) (history : Finset (Coordinate → Bool))
    (pending : Coordinate → Bool) (label evaluate : (Coordinate → Bool) → Bool)
    (sizeBound : support.card ≤ fresh.card)
    (depends : ∀ x y, (∀ i ∈ support, x i = y i) → evaluate x = evaluate y)
    (accepts : evaluate pending = true)
    (covers : ∀ f ∈ fresh, f ∉ support →
      ∃ x ∈ history, label x = false ∧ ∀ i ∈ support, x i = pending i)
    (conflict : ∃ a ∈ history, ∃ b ∈ history,
      label a ≠ label b ∧ ∀ i ∈ fresh, a i = b i) :
    ¬ (∀ x ∈ history, evaluate x = label x) := by
  intro consistent
  have equal := PvsNP.fitted_projection_support_eq_fresh fresh support history pending label evaluate
    sizeBound depends accepts consistent covers
  obtain ⟨a, priorA, b, priorB, different, agree⟩ := conflict
  have projected : ∀ i ∈ support, a i = b i := by simpa only [equal] using agree
  apply different
  exact (consistent a priorA).symm.trans ((depends a b projected).trans (consistent b priorB))
