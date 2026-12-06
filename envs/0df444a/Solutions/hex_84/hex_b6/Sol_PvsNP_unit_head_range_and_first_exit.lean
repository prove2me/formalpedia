-- Prove2me | solution 1 for PvsNP.unit_head_range_and_first_exit
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:12:54.886745+00:00
-- url     : https://prove2.me/submissions/970cc63a-5fbb-4878-8044-36d0f16a0fda

import Mathlib

set_option autoImplicit false

namespace PvsNP.AsyncRegionGuards

/-! Prefix extrema for the signed displacement stream of one remote head. -/

@[ext] structure Summary where
  shift : ℤ
  lowest : ℤ
  highest : ℤ

def summary : List ℤ → Summary
  | [] => ⟨0, 0, 0⟩
  | d :: rest =>
    let later := summary rest
    ⟨d + later.shift, min 0 (d + later.lowest), max 0 (d + later.highest)⟩

def Summary.thenDo (earlier later : Summary) : Summary :=
  ⟨earlier.shift + later.shift, min earlier.lowest (earlier.shift + later.lowest),
    max earlier.highest (earlier.shift + later.highest)⟩

def positions (start : ℤ) : List ℤ → List ℤ
  | [] => [start]
  | d :: rest => start :: positions (start + d) rest

theorem lowest_nonpos (steps : List ℤ) : (summary steps).lowest ≤ 0 := by
  cases steps with
  | nil => exact le_rfl
  | cons d rest => exact min_le_left _ _

theorem highest_nonneg (steps : List ℤ) : 0 ≤ (summary steps).highest := by
  cases steps with
  | nil => exact le_rfl
  | cons d rest => exact le_max_left _ _

theorem summary_append (first second : List ℤ) :
    summary (first ++ second) = (summary first).thenDo (summary second) := by
  induction first with
  | nil =>
    simp only [List.nil_append, summary, Summary.thenDo, zero_add]
    rw [min_eq_right (lowest_nonpos second), max_eq_right (highest_nonneg second)]
  | cons d rest ih =>
    simp only [List.cons_append, summary, ih, Summary.thenDo]
    congr 1
    · exact (add_assoc _ _ _).symm
    · rw [← min_add_add_left, min_assoc, add_assoc]
    · rw [← max_add_add_left, max_assoc, add_assoc]

def staysIn (start lo hi : ℤ) (steps : List ℤ) : Prop :=
  ∀ x ∈ positions start steps, lo ≤ x ∧ x ≤ hi

/-- The empty prefix and the endpoint are both included in this guard. -/
theorem staysIn_iff_extrema (start lo hi : ℤ) (steps : List ℤ) :
    staysIn start lo hi steps ↔
      lo ≤ start + (summary steps).lowest ∧ start + (summary steps).highest ≤ hi := by
  induction steps generalizing start with
  | nil => simp [positions, staysIn, summary]
  | cons d rest ih =>
    simp only [staysIn, positions, List.forall_mem_cons, summary, ← min_add_add_left,
      ← max_add_add_left, add_zero, le_min_iff, max_le_iff]
    change (lo ≤ start ∧ start ≤ hi) ∧ staysIn (start + d) lo hi rest ↔ _
    rw [ih]
    simp [add_assoc, and_assoc, and_left_comm]

@[simp] theorem shift_summary (steps : List ℤ) : (summary steps).shift = steps.sum := by
  induction steps with
  | nil => rfl
  | cons d rest ih => simp [summary, ih]

theorem terminal_mem_positions (start : ℤ) (steps : List ℤ) :
    start + (summary steps).shift ∈ positions start steps := by
  induction steps generalizing start with
  | nil => simp [summary, positions]
  | cons d rest ih =>
    simpa only [summary, positions, add_assoc] using
      List.mem_cons_of_mem start (ih (start + d))

/-- A tag attached to the crossing step checks the entire pre-step residence,
then independently checks the value in the successor region. -/
theorem firstExit_of_extrema (start lo hi nextLo nextHi move : ℤ) (before : List ℤ)
    (unit : -1 ≤ move ∧ move ≤ 1) :
    (staysIn start lo hi before ∧
      let arrival := start + (summary before).shift + move
      (arrival < lo ∨ hi < arrival) ∧ nextLo ≤ arrival ∧ arrival ≤ nextHi) ↔
    (lo ≤ start + (summary before).lowest ∧ start + (summary before).highest ≤ hi) ∧
      (let departure := start + (summary before).shift
       let arrival := departure + move
       ((departure = lo ∧ move = -1) ∨ (departure = hi ∧ move = 1)) ∧
       nextLo ≤ arrival ∧ arrival ≤ nextHi) := by
  rw [← staysIn_iff_extrema]
  constructor
  · rintro ⟨inside, exits, nextLower, nextUpper⟩
    have departure := inside _ (terminal_mem_positions start before)
    refine ⟨inside, ?_, nextLower, nextUpper⟩
    omega
  · rintro ⟨inside, exits, nextLower, nextUpper⟩
    refine ⟨inside, ?_, nextLower, nextUpper⟩
    omega

/-- Integer unit steps leave no holes in the visited positions. This makes
extent summaries sufficient to search a compressed trace for a specified cell. -/
theorem mem_positions_iff_extrema (start target : ℤ) (steps : List ℤ)
    (unit : ∀ d ∈ steps, -1 ≤ d ∧ d ≤ 1) :
    target ∈ positions start steps ↔
      start + (summary steps).lowest ≤ target ∧ target ≤ start + (summary steps).highest := by
  induction steps generalizing start with
  | nil =>
    simp only [positions, List.mem_singleton, summary, add_zero]
    omega
  | cons d rest ih =>
    have hstep := unit d (List.mem_cons_self ..)
    have hrest : ∀ e ∈ rest, -1 ≤ e ∧ e ≤ 1 :=
      fun e he => unit e (List.mem_cons_of_mem _ he)
    have hlo := lowest_nonpos rest
    have hhi := highest_nonneg rest
    simp only [positions, List.mem_cons, ih (start + d) hrest, summary,
      ← min_add_add_left, ← max_add_add_left, add_zero, ← add_assoc]
    rw [min_def, max_def]
    split_ifs <;> omega

end PvsNP.AsyncRegionGuards

open PvsNP.AsyncRegionGuards

private theorem packed_summary (steps : List ℤ) :
    steps.foldr (fun (d : ℤ) (later : ℤ × ℤ × ℤ) =>
      (d + later.1, min 0 (d + later.2.1), max 0 (d + later.2.2))) (0, 0, 0) =
      ((summary steps).shift, (summary steps).lowest, (summary steps).highest) := by
  induction steps with
  | nil => rfl
  | cons d rest ih => rw [List.foldr_cons, ih]; rfl

private theorem positions_eq_scanl (start : ℤ) (steps : List ℤ) :
    positions start steps = steps.scanl (· + ·) start := by
  induction steps generalizing start with
  | nil => simp [positions]
  | cons d rest ih => simp [positions, List.scanl_cons, ih]

theorem solution
    (start lower upper nextLower nextUpper move : ℤ) (steps : List ℤ)
    (unitSteps : ∀ d ∈ steps, -1 ≤ d ∧ d ≤ 1)
    (unitExit : -1 ≤ move ∧ move ≤ 1) :
    let extrema := steps.foldr (fun (d : ℤ) (later : ℤ × ℤ × ℤ) =>
      (d + later.1, min 0 (d + later.2.1), max 0 (d + later.2.2))) (0, 0, 0)
    let visited := steps.scanl (· + ·) start
    let departure := start + extrema.1
    let arrival := departure + move
    (∀ x : ℤ, x ∈ visited ↔ start + extrema.2.1 ≤ x ∧ x ≤ start + extrema.2.2) ∧
    (((∀ x ∈ visited, lower ≤ x ∧ x ≤ upper) ∧
      (arrival < lower ∨ upper < arrival) ∧ nextLower ≤ arrival ∧ arrival ≤ nextUpper) ↔
      (lower ≤ start + extrema.2.1 ∧ start + extrema.2.2 ≤ upper) ∧
      ((departure = lower ∧ move = -1) ∨ (departure = upper ∧ move = 1)) ∧
      nextLower ≤ arrival ∧ arrival ≤ nextUpper) := by
  dsimp only
  rw [packed_summary, ← positions_eq_scanl]
  exact ⟨(fun x => mem_positions_iff_extrema start x steps unitSteps),
    firstExit_of_extrema start lower upper nextLower nextUpper move steps unitExit⟩

#print axioms solution
