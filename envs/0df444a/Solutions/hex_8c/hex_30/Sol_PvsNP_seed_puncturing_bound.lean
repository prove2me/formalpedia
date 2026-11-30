-- Prove2me | solution 1 for PvsNP.seed_puncturing_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T04:02:28.883506+00:00
-- url     : https://prove2.me/submissions/8fd16738-07bf-4922-9251-eb8d7efccf5b

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-- A common choice of d present seeds distinguishes all inputs which have
records at those seeds, when no distinct pair shares d present records. -/
theorem solution {Input Seed Record : Type}
    [DecidableEq Seed] [DecidableEq Record] [Fintype Record]
    (inputs : Finset Input) (seeds : Finset Seed)
    (record : Input → Seed → Option Record) (d : ℕ)
    (few : ∀ x ∈ inputs, ∀ y ∈ inputs, x ≠ y →
      (seeds.filter fun s => (record x s).isSome = true ∧ record x s = record y s).card < d) :
    (∑ x ∈ inputs, ((seeds.filter fun s => (record x s).isSome = true).card).choose d) ≤
      seeds.card.choose d * Fintype.card Record ^ d := by
  classical
  let present (x : Input) := seeds.filter fun s => (record x s).isSome = true
  let choices := seeds.powersetCard d
  let eligible (selection : Finset Seed) := inputs.filter fun x => selection ⊆ present x
  change (∑ x ∈ inputs, (present x).card.choose d) ≤ seeds.card.choose d * Fintype.card Record ^ d
  have presentSubset (x : Input) : present x ⊆ seeds := Finset.filter_subset _ _
  have hasSymbol (selection : Finset Seed) (x : eligible selection) (s : selection) :
      (record x.val s.val).isSome = true :=
    (Finset.mem_filter.mp ((Finset.mem_filter.mp x.property).2 s.property)).2
  have selectionCapacity (selection : Finset Seed) (chosen : selection ∈ choices) :
      (eligible selection).card ≤ Fintype.card Record ^ d := by
    obtain ⟨contained, size⟩ := Finset.mem_powersetCard.mp chosen
    let word (x : eligible selection) (s : selection) : Record :=
      (record x.val s.val).get (hasSymbol selection x s)
    have unique : Function.Injective word := by
      intro x y equal
      apply Subtype.ext
      by_contra distinct
      have agrees : selection ⊆
          seeds.filter fun s => (record x.val s).isSome = true ∧ record x.val s = record y.val s := by
        intro s selected
        let index : selection := ⟨s, selected⟩
        have atIndex := congrFun equal index
        have same : record x.val s = record y.val s := by
          rw [← Option.some_get (hasSymbol selection x index),
            ← Option.some_get (hasSymbol selection y index)]
          exact congrArg Option.some atIndex
        exact Finset.mem_filter.mpr ⟨contained selected, hasSymbol selection x index, same⟩
      have enough := Finset.card_le_card agrees
      rw [size] at enough
      exact (not_le_of_gt (few x.val (Finset.mem_filter.mp x.property).1
        y.val (Finset.mem_filter.mp y.property).1 distinct)) enough
    simpa only [Fintype.card_fun, Fintype.card_coe, size] using
      Fintype.card_le_of_injective word unique
  have chooseFromPresent (x : Input) :
      (present x).card.choose d = (choices.filter fun selection => selection ⊆ present x).card := by
    rw [← Finset.card_powersetCard]
    congr 1
    ext selection
    simp only [Finset.mem_powersetCard, Finset.mem_filter, choices]
    exact ⟨fun ⟨inside, size⟩ => ⟨⟨inside.trans (presentSubset x), size⟩, inside⟩,
      fun ⟨⟨_, size⟩, inside⟩ => ⟨inside, size⟩⟩
  calc
    (∑ x ∈ inputs, (present x).card.choose d) =
        ∑ x ∈ inputs, (choices.filter fun selection => selection ⊆ present x).card :=
      Finset.sum_congr rfl (fun x _ => chooseFromPresent x)
    _ = ∑ x ∈ inputs, ∑ selection ∈ choices, if selection ⊆ present x then 1 else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ selection ∈ choices, ∑ x ∈ inputs, if selection ⊆ present x then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ selection ∈ choices, (eligible selection).card := by
      simp only [eligible, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ ≤ ∑ _ ∈ choices, Fintype.card Record ^ d :=
      Finset.sum_le_sum selectionCapacity
    _ = seeds.card.choose d * Fintype.card Record ^ d := by
      simp [choices]
