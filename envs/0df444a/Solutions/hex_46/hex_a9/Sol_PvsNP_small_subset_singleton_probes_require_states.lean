-- Prove2me | solution 1 for PvsNP.small_subset_singleton_probes_require_states
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T01:34:20.147453+00:00
-- url     : https://prove2.me/submissions/fee91bba-9ec9-4b73-a1c1-9f727283b12a

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

theorem solution {Index State : Type}
    [DecidableEq Index] [Fintype State] (indices : Finset Index) (t : ℕ)
    (encode : Finset Index → State) (probe : Index → State → Bool)
    (on off : Index → Bool) (distinguishes : ∀ i ∈ indices, on i ≠ off i)
    (answers : ∀ x ∈ indices.powersetCard t, ∀ i ∈ indices,
      probe i (encode x) = if i ∈ x then on i else off i) :
    indices.card.choose t ≤ Fintype.card State := by
  have inject : Function.Injective (fun x : indices.powersetCard t => encode x.val) := by
    intro a b same
    apply Subtype.ext
    ext i
    have includedA := (Finset.mem_powersetCard.mp a.prop).1
    have includedB := (Finset.mem_powersetCard.mp b.prop).1
    by_cases within : i ∈ indices
    · have e := congrArg (probe i) same
      change probe i (encode a.val) = probe i (encode b.val) at e
      rw [answers a.val a.prop i within, answers b.val b.prop i within] at e
      by_cases ha : i ∈ a.val <;> by_cases hb : i ∈ b.val
      · exact iff_of_true ha hb
      · exact False.elim (distinguishes i within (by simpa [ha, hb] using e))
      · exact False.elim (distinguishes i within (by simpa [ha, hb] using e.symm))
      · exact iff_of_false ha hb
    · exact iff_of_false (fun h => within (includedA h)) (fun h => within (includedB h))
  simpa only [Fintype.card_coe, Finset.card_powersetCard] using
    Fintype.card_le_of_injective _ inject
