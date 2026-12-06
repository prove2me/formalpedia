-- Prove2me | solution 1 for PvsNP.repeated_shift_choices_form_a_bounded_union_of_progressions
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:19:05.136158+00:00
-- url     : https://prove2.me/submissions/944768a1-c3ee-41dd-9e2b-e64852251ad1

import Mathlib

open scoped BigOperators

namespace PvsNP.RepeatedShiftProgressions

open scoped BigOperators

def disjunctiveStep (offsets : Set ℤ) (row : ℤ → Prop) (p : ℤ) : Prop :=
  ∃ d ∈ offsets, row (p + d)

def run (schedule : List (Set ℤ)) (row : ℤ → Prop) : ℤ → Prop :=
  schedule.foldr disjunctiveStep row

theorem disjunctive_commutes (left right : Set ℤ) (row : ℤ → Prop) :
    disjunctiveStep left (disjunctiveStep right row) =
      disjunctiveStep right (disjunctiveStep left row) := by
  funext p
  apply propext
  constructor <;> rintro ⟨a, ha, b, hb, hp⟩
  · exact ⟨b, hb, a, ha, by rwa [show p + b + a = p + a + b by omega]⟩
  · exact ⟨b, hb, a, ha, by rwa [show p + b + a = p + a + b by omega]⟩

/-- Only the multiplicities of the offset sets matter in a disjunctive schedule. -/
theorem run_perm {schedule reordered : List (Set ℤ)} (same : schedule.Perm reordered)
    (row : ℤ → Prop) : run schedule row = run reordered row := by
  induction same with
  | nil => rfl
  | cons d _ ih => exact congrArg (disjunctiveStep d) ih
  | swap a b rest => exact disjunctive_commutes b a (run rest row)
  | trans _ _ ihLeft ihRight => exact ihLeft.trans ihRight

variable {Shift : Type*} [Fintype Shift]

/-- Equal-value groups can all be placed at the cheapest shift. -/
theorem cheapest_groups (cost : Shift → ℕ) (cheap : Shift)
    (minimal : ∀ j, cost cheap ≤ cost j) (groups budget : ℕ) :
    (∃ take : Shift → ℕ, (∑ j, take j) = groups ∧ (∑ j, cost j * take j) ≤ budget) ↔
      cost cheap * groups ≤ budget := by
  classical
  constructor
  · rintro ⟨take, hgroups, hbudget⟩
    calc
      cost cheap * groups = ∑ j, cost cheap * take j := by rw [← hgroups, Finset.mul_sum]
      _ ≤ ∑ j, cost j * take j :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right (take j) (minimal j)
      _ ≤ budget := hbudget
  · intro hbudget
    refine ⟨fun j => if j = cheap then groups else 0, by simp, ?_⟩
    simpa only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hbudget

/-- A bounded number of shift choices has an exact residue-vector progression description. -/
theorem progression_form (delta cost : Shift → ℕ) (cheap : Shift)
    (positive : ∀ j, 0 < cost j) (minimal : ∀ j, cost cheap ≤ cost j)
    (stride budget displacement : ℕ) (equalValue : ∀ j, delta j * cost j = stride) :
    (∃ take : Shift → ℕ,
      (∑ j, take j) ≤ budget ∧ (∑ j, delta j * take j) = displacement) ↔
    ∃ residue : Shift → ℕ, (∀ j, residue j < cost j) ∧ ∃ groups : ℕ,
      (∑ j, residue j) + cost cheap * groups ≤ budget ∧
      displacement = (∑ j, delta j * residue j) + stride * groups := by
  classical
  have weighted (residue groups : Shift → ℕ) :
      (∑ j, delta j * (residue j + cost j * groups j)) =
        (∑ j, delta j * residue j) + stride * ∑ j, groups j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.mul_add, ← Nat.mul_assoc, equalValue]
  have uses (residue groups : Shift → ℕ) :
      (∑ j, (residue j + cost j * groups j)) =
        (∑ j, residue j) + ∑ j, cost j * groups j := Finset.sum_add_distrib
  constructor
  · rintro ⟨take, within, hsum⟩
    let residue (j : Shift) := take j % cost j
    let groups (j : Shift) := take j / cost j
    have take_eq : take = fun j => residue j + cost j * groups j := by
      funext j
      exact (Nat.mod_add_div (take j) (cost j)).symm
    rw [take_eq, uses] at within
    rw [take_eq, weighted] at hsum
    have minimal_cost : cost cheap * (∑ j, groups j) ≤ ∑ j, cost j * groups j :=
      (cheapest_groups cost cheap minimal _ _).mp ⟨groups, rfl, le_rfl⟩
    exact ⟨residue, fun j => Nat.mod_lt _ (positive j), ∑ j, groups j,
      (Nat.add_le_add_left minimal_cost _).trans within, hsum.symm⟩
  · rintro ⟨residue, _, groups, within, heq⟩
    let budgetLeft := budget - ∑ j, residue j
    have residueFits : (∑ j, residue j) ≤ budget := by omega
    have cheapFits : cost cheap * groups ≤ budgetLeft := by
      dsimp [budgetLeft]
      omega
    obtain ⟨allocated, hgroups, hcost⟩ := (cheapest_groups cost cheap minimal _ _).mpr cheapFits
    refine ⟨fun j => residue j + cost j * allocated j, ?_, ?_⟩
    · rw [uses]
      dsimp [budgetLeft] at hcost
      omega
    · rw [weighted, hgroups, ← heq]

end PvsNP.RepeatedShiftProgressions

theorem solution {Shift : Type} [Fintype Shift]
    (delta cost : Shift → ℕ) (cheap : Shift)
    (positive : ∀ j, 0 < cost j) (minimal : ∀ j, cost cheap ≤ cost j)
    (stride budget displacement : ℕ) (equalValue : ∀ j, delta j * cost j = stride) :
    (∃ take : Shift → ℕ,
      (∑ j, take j) ≤ budget ∧ (∑ j, delta j * take j) = displacement) ↔
    ∃ residue : Shift → ℕ, (∀ j, residue j < cost j) ∧ ∃ groups : ℕ,
      (∑ j, residue j) + cost cheap * groups ≤ budget ∧
      displacement = (∑ j, delta j * residue j) + stride * groups := by
  exact PvsNP.RepeatedShiftProgressions.progression_form
    delta cost cheap positive minimal stride budget displacement equalValue
