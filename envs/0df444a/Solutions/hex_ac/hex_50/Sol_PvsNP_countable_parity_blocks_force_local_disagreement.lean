-- Prove2me | solution 1 for PvsNP.countable_parity_blocks_force_local_disagreement
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:14:07.310502+00:00
-- url     : https://prove2.me/submissions/dc4ba89b-a36f-4608-b5c9-e3ad8becbc13

import Mathlib

set_option autoImplicit false

namespace PvsNP.CofinalOracleStage

open scoped BigOperators

def agreeOn {Address : Type} (bits : Finset Address) (x y : Address → Bool) : Prop :=
  ∀ a ∈ bits, x a = y a

def parity {Address : Type} (block : Finset Address) (oracle : Address → Bool) : Bool :=
  decide ((∑ a ∈ block, (oracle a).toNat) % 2 = 1)

def flip {Address : Type} [DecidableEq Address] (i : Address) (oracle : Address → Bool) :
    Address → Bool := Function.update oracle i (!oracle i)

theorem flip_agrees {Address : Type} [DecidableEq Address] {i : Address}
    {locked : Finset Address} (free : i ∉ locked) (oracle : Address → Bool) :
    agreeOn locked oracle (flip i oracle) := by
  intro a inside
  have away : a ≠ i := fun same => free (same ▸ inside)
  simp [flip, Function.update_of_ne away]

theorem parity_flip {Address : Type} [DecidableEq Address] {i : Address}
    {block : Finset Address} (inside : i ∈ block) (oracle : Address → Bool) :
    parity block (flip i oracle) = !parity block oracle := by
  have tail : ∑ a ∈ block.erase i, (flip i oracle a).toNat =
      ∑ a ∈ block.erase i, (oracle a).toNat := by
    apply Finset.sum_congr rfl
    intro a ha
    simp [flip, Function.update_of_ne (Finset.mem_erase.mp ha).1]
  unfold parity
  rw [← Finset.sum_erase_add _ _ inside, ← Finset.sum_erase_add _ _ inside, tail]
  simp only [flip, Function.update_self]
  let total := ∑ a ∈ block.erase i, (oracle a).toNat
  change decide ((total + (!oracle i).toNat) % 2 = 1) =
    !decide ((total + (oracle i).toNat) % 2 = 1)
  cases h : oracle i <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true,
    Bool.toNat_false, Nat.add_zero] <;> by_cases odd : total % 2 = 1 <;> simp [odd] <;> omega

/-- A fresh parity block can enforce complementarity with any acceptance
predicate that has short certificates of queried values. -/
theorem extend_forced_disagreement {Address : Type} [DecidableEq Address]
    (block locked : Finset Address) (budget : ℕ) (base : Address → Bool)
    (prior accepts : (Address → Bool) → Prop)
    (available : ∃ oracle, prior oracle ∧ agreeOn locked base oracle)
    (invariant : ∀ oracle i, i ∈ block → prior oracle → prior (flip i oracle))
    (support : ∀ oracle, accepts oracle → ∃ reads : Finset Address, reads.card ≤ budget ∧
      ∀ next, agreeOn reads oracle next → accepts next)
    (capacity : locked.card + budget < block.card) :
    ∃ next : Address → Bool, ∃ newLocks : Finset Address,
      prior next ∧ agreeOn locked base next ∧ newLocks.card ≤ budget ∧
      ∀ future, prior future → agreeOn locked base future → agreeOn newLocks next future →
        parity block future = parity block next →
        (accepts future ↔ parity block future = false) := by
  classical
  have room (reads : Finset Address) (size : reads.card ≤ budget) :
      ∃ i ∈ block, i ∉ locked ∪ reads := by
    by_contra exhausted
    have contained : block ⊆ locked ∪ reads := by
      intro i inside
      by_contra free
      exact exhausted ⟨i, inside, free⟩
    have count := (Finset.card_le_card contained).trans (Finset.card_union_le locked reads)
    omega
  by_cases found : ∃ oracle, prior oracle ∧ agreeOn locked base oracle ∧ accepts oracle
  · obtain ⟨oracle, old, same, yes⟩ := found
    obtain ⟨reads, size, acceptsWhen⟩ := support oracle yes
    obtain ⟨i, inBlock, free⟩ := room reads size
    have freeLock : i ∉ locked := fun h => free (Finset.mem_union_left _ h)
    have freeReads : i ∉ reads := fun h => free (Finset.mem_union_right _ h)
    cases actual : parity block oracle with
    | false =>
      refine ⟨oracle, reads, old, same, size, ?_⟩
      intro future _ _ whenSame correct
      have futureYes := acceptsWhen future whenSame
      simp [futureYes, correct, actual]
    | true =>
      refine ⟨flip i oracle, reads, invariant _ _ inBlock old, ?_, size, ?_⟩
      · intro a aLocked
        exact (same a aLocked).trans (flip_agrees freeLock oracle a aLocked)
      · intro future _ _ whenSame correct
        have futureYes : accepts future := acceptsWhen future (fun a ha =>
          (flip_agrees freeReads oracle a ha).trans (whenSame a ha))
        simp [futureYes, correct, parity_flip inBlock oracle, actual]
  · obtain ⟨oracle, old, same⟩ := available
    obtain ⟨i, inBlock, free⟩ := room ∅ (by simp)
    have freeLock : i ∉ locked := fun h => free (Finset.mem_union_left _ h)
    cases actual : parity block oracle with
    | false =>
      refine ⟨flip i oracle, ∅, invariant _ _ inBlock old, ?_, by simp, ?_⟩
      · intro a aLocked
        exact (same a aLocked).trans (flip_agrees freeLock oracle a aLocked)
      · intro future futureOld futureSame _ correct
        have no : ¬ accepts future := fun yes => found ⟨future, futureOld, futureSame, yes⟩
        simp [no, correct, parity_flip inBlock oracle, actual]
    | true =>
      refine ⟨oracle, ∅, old, same, by simp, ?_⟩
      intro future futureOld futureSame _ correct
      have no : ¬ accepts future := fun yes => found ⟨future, futureOld, futureSame, yes⟩
      simp [no, correct, actual]

theorem parity_congr {Address : Type} {block : Finset Address}
    {x y : Address → Bool} (same : agreeOn block x y) :
    parity block x = parity block y := by
  unfold parity
  have sums : ∑ a ∈ block, (x a).toNat = ∑ a ∈ block, (y a).toNat := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [same a ha]
  rw [sums]

private structure State (blocks : ℕ → Finset ℕ)
    (accepts : ℕ → (ℕ → Bool) → Prop) (budget : ℕ → ℕ) (n : ℕ) where
  sample : ℕ → Bool
  locked : Finset ℕ
  contains : Finset.range n ⊆ locked
  size : locked.card ≤ ∑ i ∈ Finset.range n, (budget i + 1)
  forces : ∀ future, agreeOn locked sample future →
    (∀ i < n, parity (blocks i) future = parity (blocks i) sample) →
    ∀ i < n, accepts i future ↔ parity (blocks i) future = false

private def stateExtends {blocks : ℕ → Finset ℕ} {accepts : ℕ → (ℕ → Bool) → Prop}
    {budget : ℕ → ℕ} {n m : ℕ} (s : State blocks accepts budget n)
    (t : State blocks accepts budget m) : Prop :=
  s.locked ⊆ t.locked ∧ agreeOn s.locked s.sample t.sample ∧
    ∀ i < n, parity (blocks i) t.sample = parity (blocks i) s.sample

private theorem extends_refl {blocks : ℕ → Finset ℕ} {accepts : ℕ → (ℕ → Bool) → Prop}
    {budget : ℕ → ℕ} {n : ℕ} (s : State blocks accepts budget n) : stateExtends s s := by
  exact ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem extends_trans {blocks : ℕ → Finset ℕ} {accepts : ℕ → (ℕ → Bool) → Prop}
    {budget : ℕ → ℕ} {n m p : ℕ} {s : State blocks accepts budget n}
    {t : State blocks accepts budget m} {u : State blocks accepts budget p}
    (sizes : n ≤ m) (first : stateExtends s t) (second : stateExtends t u) : stateExtends s u := by
  refine ⟨first.1.trans second.1, ?_, ?_⟩
  · exact fun i h => (first.2.1 i h).trans (second.2.1 i (first.1 h))
  · exact fun i h => (second.2.2 i (h.trans_le sizes)).trans (first.2.2 i h)

private theorem stage_successor {blocks : ℕ → Finset ℕ}
    {accepts : ℕ → (ℕ → Bool) → Prop} {budget : ℕ → ℕ} {n : ℕ}
    (disjoint : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    (support : ∀ i oracle, accepts i oracle → ∃ reads : Finset ℕ, reads.card ≤ budget i ∧
      ∀ next, agreeOn reads oracle next → accepts i next)
    (room : (∑ i ∈ Finset.range n, (budget i + 1)) + budget n < (blocks n).card)
    (s : State blocks accepts budget n) :
    ∃ t : State blocks accepts budget (n+1), stateExtends s t := by
  let prior := fun oracle => ∀ i < n, parity (blocks i) oracle = parity (blocks i) s.sample
  have available : ∃ oracle, prior oracle ∧ agreeOn s.locked s.sample oracle :=
    ⟨s.sample, fun _ _ => rfl, fun _ _ => rfl⟩
  have invariant : ∀ oracle a, a ∈ blocks n → prior oracle → prior (flip a oracle) := by
    intro oracle a fresh old i hi
    have away : a ∉ blocks i := fun h =>
      (Finset.disjoint_left.mp (disjoint hi.ne)) h fresh
    exact (parity_congr (flip_agrees away oracle)).symm.trans (old i hi)
  have capacity : s.locked.card + budget n < (blocks n).card :=
    (Nat.add_le_add_right s.size _).trans_lt room
  obtain ⟨next, reads, old, same, size, forces⟩ :=
    extend_forced_disagreement (blocks n) s.locked (budget n) s.sample
      prior (accepts n) available invariant (support n) capacity
  let locked := insert n (s.locked ∪ reads)
  have prev : s.locked ⊆ locked := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have read : reads ⊆ locked := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  have contains : Finset.range (n+1) ⊆ locked := by
    intro i hi
    have within := Finset.mem_range.mp hi
    by_cases eq : i = n
    · simp [locked, eq]
    · exact prev (s.contains (Finset.mem_range.mpr (by omega)))
  have count : locked.card ≤ ∑ i ∈ Finset.range (n+1), (budget i + 1) := by
    rw [Finset.sum_range_succ]
    have insertBound := Finset.card_insert_le n (s.locked ∪ reads)
    have unionBound := Finset.card_union_le s.locked reads
    change (insert n (s.locked ∪ reads)).card ≤ _
    have before := s.size
    omega
  let t : State blocks accepts budget (n+1) := ⟨next, locked, contains, count, by
    intro future agreement parityStable i index
    have baseStable : agreeOn s.locked s.sample future := fun a h =>
      (same a h).trans (agreement a (prev h))
    have earlierStable : prior future := fun j hj =>
      (parityStable j (by omega)).trans (old j hj)
    by_cases eq : i = n
    · subst i
      exact forces future earlierStable baseStable (fun a h => agreement a (read h))
        (parityStable n (by omega))
    · exact s.forces future baseStable earlierStable i (by omega)⟩
  exact ⟨t, prev, same, old⟩

/-- One oracle simultaneously disagrees with a countable sequence of locally
witnessed acceptance predicates on disjoint parity blocks, provided each new
block exceeds the cumulative lock budget. -/
theorem simultaneous_forced_disagreement (blocks : ℕ → Finset ℕ)
    (accepts : ℕ → (ℕ → Bool) → Prop) (budget : ℕ → ℕ)
    (disjoint : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    (support : ∀ i oracle, accepts i oracle → ∃ reads : Finset ℕ, reads.card ≤ budget i ∧
      ∀ next, agreeOn reads oracle next → accepts i next)
    (room : ∀ n, (∑ i ∈ Finset.range n, (budget i + 1)) + budget n < (blocks n).card) :
    ∃ oracle : ℕ → Bool, ∀ i, accepts i oracle ↔ parity (blocks i) oracle = false := by
  classical
  let first : State blocks accepts budget 0 :=
    ⟨fun _ => false, ∅, by simp, by simp, by intro future agree stable i hi; omega⟩
  let next := fun (n : ℕ) (s : State blocks accepts budget n) =>
    Classical.choose (stage_successor disjoint support (room n) s)
  let chain : (n : ℕ) → State blocks accepts budget n := fun n =>
    Nat.rec first next n
  have link (n : ℕ) : stateExtends (chain n) (chain (n+1)) :=
    Classical.choose_spec (stage_successor disjoint support (room n) (chain n))
  have later {n m : ℕ} (ordered : n ≤ m) : stateExtends (chain n) (chain m) := by
    induction m, ordered using Nat.le_induction with
    | base => exact extends_refl _
    | succ m ordered ih => exact extends_trans ordered ih (link m)
  let oracle := fun a => (chain (a+1)).sample a
  have lockedAgree (n : ℕ) : agreeOn (chain n).locked (chain n).sample oracle := by
    intro a ha
    change (chain n).sample a = (chain (a+1)).sample a
    rcases Nat.le_total n (a+1) with ordered | ordered
    · exact (later ordered).2.1 a ha
    · have chosen : a ∈ (chain (a+1)).locked :=
        (chain (a+1)).contains (Finset.mem_range.mpr (by omega))
      exact ((later ordered).2.1 a chosen).symm
  have parityAgree (n i : ℕ) (hi : i < n) :
      parity (blocks i) oracle = parity (blocks i) (chain n).sample := by
    let m := n + (blocks i).sup id + 1
    have ordered : n ≤ m := by dsimp [m]; omega
    have same : agreeOn (blocks i) (chain m).sample oracle := by
      intro a ha
      have max : a ≤ (blocks i).sup id := Finset.le_sup (f := id) ha
      have picked : a ∈ (chain m).locked := (chain m).contains
        (Finset.mem_range.mpr (by dsimp [m]; omega))
      exact lockedAgree m a picked
    exact (parity_congr same).symm.trans ((later ordered).2.2 i hi)
  refine ⟨oracle, fun i => ?_⟩
  exact (chain (i+1)).forces oracle (lockedAgree (i+1)) (parityAgree (i+1)) i (by omega)

end PvsNP.CofinalOracleStage

theorem solution (blocks : ℕ → Finset ℕ)
    (accepts : ℕ → (ℕ → Bool) → Prop) (budget : ℕ → ℕ)
    (disjoint : Pairwise (fun i j => Disjoint (blocks i) (blocks j))) :
    let agree := fun (bits : Finset ℕ) (x y : ℕ → Bool) =>
      ∀ a ∈ bits, x a = y a
    let parity := fun (block : Finset ℕ) (oracle : ℕ → Bool) =>
      decide ((∑ a ∈ block, (oracle a).toNat) % 2 = 1)
    (∀ i oracle, accepts i oracle → ∃ reads : Finset ℕ, reads.card ≤ budget i ∧
      ∀ next, agree reads oracle next → accepts i next) →
    (∀ n, (∑ i ∈ Finset.range n, (budget i + 1)) + budget n < (blocks n).card) →
    ∃ oracle : ℕ → Bool, ∀ i, accepts i oracle ↔ parity (blocks i) oracle = false := by
  dsimp only
  intro support room
  exact PvsNP.CofinalOracleStage.simultaneous_forced_disagreement blocks accepts budget
    disjoint support room

#print axioms solution
