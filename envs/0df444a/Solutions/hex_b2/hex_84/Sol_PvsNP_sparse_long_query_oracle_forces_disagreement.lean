-- Prove2me | solution 1 for PvsNP.sparse_long_query_oracle_forces_disagreement
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:14:07.244252+00:00
-- url     : https://prove2.me/submissions/d5d07168-b3f5-4a39-b969-038a9dd06502

import Mathlib

set_option autoImplicit false

namespace PvsNP.LongQueryOracle

/-- A stage sets its own address to the complement of its current verdict. -/
def stage {Address : Type} [DecidableEq Address] (base : Address → Bool)
    (challenge : ℕ → Address) (verdict : ℕ → (Address → Bool) → Bool) :
    ℕ → Address → Bool
  | 0 => base
  | n+1 => Function.update (stage base challenge verdict n) (challenge n)
      (!(verdict n (stage base challenge verdict n)))

/-- An address that cannot occur between two stages retains its value. -/
theorem stage_same {Address : Type} [DecidableEq Address] (base : Address → Bool)
    (challenge : ℕ → Address) (verdict : ℕ → (Address → Bool) → Bool)
    (address : Address) {m n : ℕ} (ordered : m ≤ n)
    (absent : ∀ i, m ≤ i → i < n → challenge i ≠ address) :
    stage base challenge verdict n address = stage base challenge verdict m address := by
  induction n, ordered using Nat.le_induction with
  | base => rfl
  | succ n ordered ih =>
    have away : address ≠ challenge n := (absent n ordered (by omega)).symm
    rw [stage, Function.update_of_ne away]
    exact ih (fun i lo hi => absent i lo (by omega))

/-- The oracle is evaluated at an address-dependent finite stage. -/
def finalOracle {Address : Type} [DecidableEq Address] (base : Address → Bool)
    (challenge : ℕ → Address) (verdict : ℕ → (Address → Bool) → Bool)
    (rank : Address → ℕ) (stop : ℕ → ℕ) (address : Address) : Bool :=
  stage base challenge verdict (stop (rank address)) address

/-- Only the initial finite segment of challenges can change addresses below
any given rank. The cutoff can overestimate the number of changes. -/
theorem finite_change_bound {Address : Type} [DecidableEq Address]
    (base : Address → Bool) (challenge : ℕ → Address)
    (verdict : ℕ → (Address → Bool) → Bool) (rank : Address → ℕ) (stop : ℕ → ℕ)
    (stopMono : Monotone stop)
    (budget : ℕ) (observed : Finset Address)
    (observedRanks : ∀ a ∈ observed, rank a ≤ budget) :
    (observed.filter (fun a => finalOracle base challenge verdict rank stop a ≠ base a)).card
      ≤ stop budget := by
  have belongs : observed.filter (fun a => finalOracle base challenge verdict rank stop a ≠ base a)
      ⊆ (Finset.range (stop budget)).image challenge := by
    intro a found
    obtain ⟨seen, changed⟩ := Finset.mem_filter.mp found
    by_contra absent
    have keeps := stage_same base challenge verdict a (Nat.zero_le (stop (rank a))) (fun i _ hi => by
      intro same
      apply absent
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr (hi.trans_le (stopMono (observedRanks a seen))), same⟩)
    exact changed keeps
  exact (Finset.card_le_card belongs).trans ((Finset.card_image_le).trans_eq (Finset.card_range _))

/-- Distinct challenge addresses of rank higher than the current query
budget can force every verdict to disagree with its challenge bit. -/
theorem sparse_oracle_forces_all_disagreements {Address : Type} [DecidableEq Address]
    (base : Address → Bool) (challenge : ℕ → Address)
    (verdict : ℕ → (Address → Bool) → Bool) (rank : Address → ℕ)
    (budget stop : ℕ → ℕ) (budgetMono : Monotone budget)
    (fresh : Function.Injective challenge)
    (beyond : ∀ i, budget i < rank (challenge i))
    (located : ∀ i, i < stop (rank (challenge i)))
    (bounded : ∀ i (x y : Address → Bool),
      (∀ a, rank a ≤ budget i → x a = y a) → verdict i x = verdict i y) :
    ∀ i,
      finalOracle base challenge verdict rank stop (challenge i) =
        !(verdict i (finalOracle base challenge verdict rank stop)) := by
  intro i
  have verdictFixed : verdict i (finalOracle base challenge verdict rank stop) =
      verdict i (stage base challenge verdict i) := by
    apply bounded
    intro a low
    unfold finalOracle
    rcases Nat.le_total i (stop (rank a)) with late | early
    · apply stage_same base challenge verdict a late
      intro j reaches _ same
      have tooHigh := (low.trans (budgetMono reaches)).trans_lt (beyond j)
      rw [same] at tooHigh
      exact Nat.lt_irrefl _ tooHigh
    · symm
      apply stage_same base challenge verdict a early
      intro j reaches _ same
      have inTime := located j
      rw [same] at inTime
      omega
  have marker := stage_same base challenge verdict (challenge i)
    (show i+1 ≤ stop (rank (challenge i)) from located i)
    (fun j later _ same => by
      have eq := fresh same
      omega)
  change stage base challenge verdict (stop (rank (challenge i))) (challenge i) = _
  rw [marker, stage, Function.update_self, verdictFixed]


end PvsNP.LongQueryOracle

theorem solution {Address : Type} [DecidableEq Address]
    (base : Address → Bool) (challenge : ℕ → Address)
    (verdict : ℕ → (Address → Bool) → Bool) (rank : Address → ℕ)
    (budget stop : ℕ → ℕ) (budgetMono : Monotone budget) (stopMono : Monotone stop)
    (fresh : Function.Injective challenge)
    (beyond : ∀ i, budget i < rank (challenge i))
    (located : ∀ i, i < stop (rank (challenge i)))
    (bounded : ∀ i (x y : Address → Bool),
      (∀ a, rank a ≤ budget i → x a = y a) → verdict i x = verdict i y) :
    ∃ oracle : Address → Bool,
      (∀ i, oracle (challenge i) = !(verdict i oracle)) ∧
      ∀ limit (observed : Finset Address), (∀ a ∈ observed, rank a ≤ limit) →
        (observed.filter (fun a => oracle a ≠ base a)).card ≤ stop limit := by
  refine ⟨PvsNP.LongQueryOracle.finalOracle base challenge verdict rank stop, ?_, ?_⟩
  · exact PvsNP.LongQueryOracle.sparse_oracle_forces_all_disagreements
      base challenge verdict rank budget stop budgetMono fresh beyond located bounded
  · exact PvsNP.LongQueryOracle.finite_change_bound base challenge verdict rank stop stopMono
