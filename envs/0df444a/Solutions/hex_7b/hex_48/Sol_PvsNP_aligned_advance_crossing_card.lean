-- Prove2me | solution 1 for PvsNP.aligned_advance_crossing_card
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T02:37:48.552425+00:00
-- url     : https://prove2.me/submissions/4001cb52-a02f-4c10-a4f8-6458f0e06d98

import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem solution {Tick : Type} [DecidableEq Tick]
    (advances : Finset Tick) (raw before after : Tick → ℤ)
    (edge : ℤ) (width : ℕ)
    (unique : Set.InjOn raw ↑advances)
    (unit : ∀ t ∈ advances, before t - 1 ≤ after t ∧ after t ≤ before t + 1)
    (aligned : ∀ t ∈ advances, before t - (width : ℤ) ≤ raw t ∧
      raw t ≤ before t + (width : ℤ)) :
    (advances.filter (fun t => (before t ≤ edge ∧ edge < after t) ∨
      (after t ≤ edge ∧ edge < before t))).card ≤ 2 * width + 2 := by
  let crossing := advances.filter (fun t => (before t ≤ edge ∧ edge < after t) ∨
    (after t ≤ edge ∧ edge < before t))
  let band := Finset.Icc (edge - (width : ℤ)) (edge + 1 + (width : ℤ))
  have cardBound : crossing.card ≤ band.card := by
    apply Finset.card_le_card_of_injOn raw
    · intro t ht
      obtain ⟨advancing, sides⟩ := Finset.mem_filter.mp ht
      obtain ⟨stepLeft, stepRight⟩ := unit t advancing
      obtain ⟨rawLeft, rawRight⟩ := aligned t advancing
      have inBand : edge - (width : ℤ) ≤ raw t ∧ raw t ≤ edge + 1 + (width : ℤ) := by
        rcases sides with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> omega
      exact Finset.mem_Icc.mpr inBand
    · exact unique.mono (fun _ ht => (Finset.mem_filter.mp ht).1)
  have bandCard : band.card = 2 * width + 2 := by
    dsimp [band]
    rw [Int.card_Icc]
    omega
  exact cardBound.trans_eq bandCard

#print axioms solution
