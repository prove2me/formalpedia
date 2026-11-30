-- Prove2me | solution 1 for PvsNP.SupportTransitionCost.weighted_support_switches_lower
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T18:15:13.359198+00:00
-- url     : https://prove2.me/submissions/784b0606-8f40-4e62-a24a-5f48f3454018

import Mathlib

namespace PvsNPSupportTransitionCost

/-- Sum the charges on the consecutive pairs in a visit order. -/
def adjacentCost {Value : Type*} (toll : Value → Value → ℕ) : List Value → ℕ
  | first :: second :: rest => toll first second + adjacentCost toll (second :: rest)
  | _ => 0

private def switch {Value : Type*} [DecidableEq Value] (first second : Value) : ℕ :=
  if first = second then 0 else 1

/-- Visiting distinct values requires new-value transitions, except the first value. -/
theorem card_le_adjacent_switches_add_one {Value : Type*} [DecidableEq Value]
    (visits : List Value) : visits.toFinset.card ≤ adjacentCost switch visits + 1 := by
  induction visits with
  | nil => simp [adjacentCost]
  | cons first tail ih =>
    cases tail with
    | nil => simp [adjacentCost]
    | cons second rest =>
      by_cases same : first = second
      · subst first
        simpa [adjacentCost, switch] using ih
      · have addsAtMostOne :=
          Finset.card_insert_le first (second :: rest).toFinset
        simp only [List.toFinset_cons] at addsAtMostOne ih ⊢
        simp only [adjacentCost, switch, if_neg same]
        omega

/-- Charge one unit when a set of coordinates changes its projected assignment. -/
def supportSwitch {Index : Type*} [DecidableEq Index] (support : Finset Index)
    (first second : Index → Bool) : ℕ :=
  switch (fun i : support => first i) (fun i : support => second i)

private theorem adjacentCost_map {Value Next : Type*} (toll : Next → Next → ℕ)
    (transform : Value → Next) (visits : List Value) :
    adjacentCost toll (visits.map transform) =
      adjacentCost (fun first second => toll (transform first) (transform second)) visits := by
  induction visits with
  | nil => rfl
  | cons first tail ih =>
    cases tail with
    | nil => rfl
    | cons second rest =>
      simp only [List.map_cons, adjacentCost]
      rw [← ih]
      rfl

/-- A traversal of the entire cube changes any projection at least enough
times to visit all its patterns. -/
theorem projection_switches_lower {Index : Type*} [DecidableEq Index]
    (visits : List (Index → Bool)) (covers : ∀ x, x ∈ visits) (support : Finset Index) :
    2 ^ support.card - 1 ≤ adjacentCost (supportSwitch support) visits := by
  let project (assignment : Index → Bool) : support → Bool := fun i => assignment i
  have allValues : (visits.map project).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro restricted
    let full (i : Index) : Bool := if found : i ∈ support then restricted ⟨i, found⟩ else false
    have recovers : project full = restricted := by
      funext i
      simp [project, full, i.property]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨full, covers full, recovers⟩)
  have count := card_le_adjacent_switches_add_one (visits.map project)
  rw [allValues, Finset.card_univ, adjacentCost_map] at count
  have cardinality : Fintype.card (support → Bool) = 2 ^ support.card := by simp
  rw [cardinality] at count
  change 2 ^ support.card - 1 ≤
    adjacentCost (fun a b => switch (project a) (project b)) visits
  omega

private theorem adjacentCost_weighted_sum {Value Label : Type*} (labels : Finset Label)
    (weight : Label → ℕ) (toll : Label → Value → Value → ℕ) (visits : List Value) :
    adjacentCost (fun a b => ∑ label ∈ labels, weight label * toll label a b) visits =
      ∑ label ∈ labels, weight label * adjacentCost (toll label) visits := by
  induction visits with
  | nil => simp [adjacentCost]
  | cons first tail ih =>
    cases tail with
    | nil => simp [adjacentCost]
    | cons second rest =>
      rw [adjacentCost, ih, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro label _
      rw [adjacentCost, Nat.mul_add]

/-- Every full traversal pays the weighted sum of the individual support
requirements. Supports may overlap, and a transition may change several coordinates. -/
theorem weighted_support_switches_lower {Index Label : Type*} [DecidableEq Index]
    (visits : List (Index → Bool)) (covers : ∀ x, x ∈ visits)
    (labels : Finset Label) (support : Label → Finset Index) (weight : Label → ℕ) :
    (∑ label ∈ labels, weight label * (2 ^ (support label).card - 1)) ≤
      adjacentCost (fun a b => ∑ label ∈ labels, weight label * supportSwitch (support label) a b)
        visits := by
  rw [adjacentCost_weighted_sum]
  exact Finset.sum_le_sum fun label _ =>
    Nat.mul_le_mul_left _ (projection_switches_lower visits covers (support label))

private theorem adjacentCost_eq_zip_sum {Value : Type*} (toll : Value → Value → ℕ)
    (visits : List Value) :
    adjacentCost toll visits = ((visits.zip visits.tail).map (fun pair => toll pair.1 pair.2)).sum := by
  induction visits with
  | nil => rfl
  | cons first tail ih =>
    cases tail with
    | nil => rfl
    | cons second rest =>
      simpa only [adjacentCost, List.tail_cons, List.zip_cons_cons, List.map_cons,
        List.sum_cons] using congrArg (toll first second + ·) ih

theorem weighted_support_switches_zip_lower {Index Label : Type*} [DecidableEq Index]
    (visits : List (Index → Bool)) (covers : ∀ x, x ∈ visits)
    (labels : Finset Label) (support : Label → Finset Index) (weight : Label → ℕ) :
    (∑ label ∈ labels, weight label * (2 ^ (support label).card - 1)) ≤
      ((visits.zip visits.tail).map (fun pair =>
        ∑ label ∈ labels, weight label * (if ∀ i ∈ support label, pair.1 i = pair.2 i
          then 0 else 1))).sum := by
  let toll (a b : Index → Bool) : ℕ :=
    ∑ label ∈ labels, weight label * (if ∀ i ∈ support label, a i = b i then 0 else 1)
  change _ ≤ ((visits.zip visits.tail).map (fun pair => toll pair.1 pair.2)).sum
  rw [← adjacentCost_eq_zip_sum toll visits]
  have same (a b : Index → Bool) (area : Finset Index) :
      supportSwitch area a b = (if ∀ i ∈ area, a i = b i then 0 else 1) := by
    unfold supportSwitch switch
    apply if_congr _ rfl rfl
    constructor
    · intro equal i hi
      exact congrFun equal ⟨i, hi⟩
    · intro equal
      funext i
      exact equal i i.property
  simpa only [same] using weighted_support_switches_lower visits covers labels support weight

end PvsNPSupportTransitionCost


theorem solution {Index Label : Type*} [DecidableEq Index]
    (visits : List (Index → Bool)) (covers : ∀ x, x ∈ visits)
    (labels : Finset Label) (support : Label → Finset Index) (weight : Label → ℕ) :
    (∑ label ∈ labels, weight label * (2 ^ (support label).card - 1)) ≤
      ((visits.zip visits.tail).map (fun pair =>
        ∑ label ∈ labels, weight label * (if ∀ i ∈ support label, pair.1 i = pair.2 i
          then 0 else 1))).sum := by
  exact PvsNPSupportTransitionCost.weighted_support_switches_zip_lower visits covers labels support weight
