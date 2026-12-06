-- Prove2me | solution 1 for PvsNP.extremal_endpoint_masks_compose_and_read
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:13:12.286542+00:00
-- url     : https://prove2.me/submissions/c05e70bb-684d-4dae-9bd4-54850955c15c

import Mathlib

set_option autoImplicit false

namespace PvsNP.ExtremalEndpointMasks

structure Extrema where
  shift : ℤ
  low : ℤ
  high : ℤ

def Extrema.join (left right : Extrema) : Extrema :=
  ⟨left.shift + right.shift, min left.low (left.shift + right.low),
    max left.high (left.shift + right.high)⟩

structure Mask where
  low : Bool
  high : Bool
  deriving DecidableEq

def attained (start lo hi : ℤ) (e : Extrema) : Mask :=
  ⟨decide (start + e.low = lo), decide (start + e.high = hi)⟩

def contained (start lo hi : ℤ) (e : Extrema) : Prop :=
  lo ≤ start + e.low ∧ start + e.high ≤ hi

def leftMask (left right : Extrema) (m : Mask) : Mask :=
  ⟨m.low && decide (left.low = (left.join right).low),
    m.high && decide (left.high = (left.join right).high)⟩

def rightMask (left right : Extrema) (m : Mask) : Mask :=
  ⟨m.low && decide (left.shift + right.low = (left.join right).low),
    m.high && decide (left.shift + right.high = (left.join right).high)⟩

private theorem bool_and_decide (p q : Prop) [Decidable p] [Decidable q] :
    (decide p && decide q) = decide (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem bool_decide_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

theorem contained_join (start lo hi : ℤ) (left right : Extrema) :
    contained start lo hi (left.join right) ↔
      contained start lo hi left ∧ contained (start + left.shift) lo hi right := by
  simp only [contained, Extrema.join, add_min, add_max, le_min_iff, max_le_iff, add_assoc]
  tauto

theorem attained_children (start lo hi : ℤ) (left right : Extrema)
    (guard : contained start lo hi (left.join right)) :
    attained start lo hi left = leftMask left right (attained start lo hi (left.join right)) ∧
    attained (start + left.shift) lo hi right =
      rightMask left right (attained start lo hi (left.join right)) := by
  obtain ⟨hl, hh⟩ := guard
  have lowLeft : (left.join right).low ≤ left.low := min_le_left _ _
  have lowRight : (left.join right).low ≤ left.shift + right.low := min_le_right _ _
  have highLeft : left.high ≤ (left.join right).high := le_max_left _ _
  have highRight : left.shift + right.high ≤ (left.join right).high := le_max_right _ _
  have ll : start + left.low = lo ↔
      start + (left.join right).low = lo ∧ left.low = (left.join right).low := by omega
  have lh : start + left.high = hi ↔
      start + (left.join right).high = hi ∧ left.high = (left.join right).high := by omega
  have rl : (start + left.shift) + right.low = lo ↔
      start + (left.join right).low = lo ∧ left.shift + right.low = (left.join right).low := by
    omega
  have rh : (start + left.shift) + right.high = hi ↔
      start + (left.join right).high = hi ∧ left.shift + right.high = (left.join right).high := by
    omega
  simp only [attained, leftMask, rightMask, Mask.mk.injEq, bool_and_decide]
  exact ⟨⟨bool_decide_congr ll, bool_decide_congr lh⟩, ⟨bool_decide_congr rl, bool_decide_congr rh⟩⟩

def atEndpoint (lo hi position : ℤ) : Bool × Bool :=
  (decide (position = lo), decide (position = hi))

/-- Equal modes suffice for all observations at offsets covered by the same extrema. -/
theorem read_offsets_eq (lo hi first second : ℤ) (e : Extrema) (offsets : List ℤ)
    (guardFirst : contained first lo hi e) (guardSecond : contained second lo hi e)
    (same : attained first lo hi e = attained second lo hi e)
    (bounded : ∀ x ∈ offsets, e.low ≤ x ∧ x ≤ e.high) :
    offsets.map (fun x => atEndpoint lo hi (first + x)) =
      offsets.map (fun x => atEndpoint lo hi (second + x)) := by
  obtain ⟨firstLow, firstHigh⟩ := guardFirst
  obtain ⟨secondLow, secondHigh⟩ := guardSecond
  have maskLow : decide (first + e.low = lo) = decide (second + e.low = lo) :=
    congrArg Mask.low same
  have maskHigh : decide (first + e.high = hi) = decide (second + e.high = hi) :=
    congrArg Mask.high same
  apply List.map_congr_left
  intro x hx
  obtain ⟨above, below⟩ := bounded x hx
  have low : first + x = lo ↔ second + x = lo := by
    constructor
    · intro reaches
      have firstTouch : first + e.low = lo := by omega
      have secondTouch : second + e.low = lo :=
        of_decide_eq_true (maskLow.symm.trans (decide_eq_true firstTouch))
      omega
    · intro reaches
      have secondTouch : second + e.low = lo := by omega
      have firstTouch : first + e.low = lo :=
        of_decide_eq_true (maskLow.trans (decide_eq_true secondTouch))
      omega
  have high : first + x = hi ↔ second + x = hi := by
    constructor
    · intro reaches
      have firstTouch : first + e.high = hi := by omega
      have secondTouch : second + e.high = hi :=
        of_decide_eq_true (maskHigh.symm.trans (decide_eq_true firstTouch))
      omega
    · intro reaches
      have secondTouch : second + e.high = hi := by omega
      have firstTouch : first + e.high = hi :=
        of_decide_eq_true (maskHigh.trans (decide_eq_true secondTouch))
      omega
  exact Prod.ext (bool_decide_congr low) (bool_decide_congr high)

/-- Unfolding a straight-line production into a tree does not change its two mask modes. -/
inductive Word where
  | empty
  | step (move : ℤ)
  | append (left right : Word)

def Word.extrema : Word → Extrema
  | .empty => ⟨0, 0, 0⟩
  | .step d => ⟨d, min 0 d, max 0 d⟩
  | .append left right => left.extrema.join right.extrema

def Word.moves : Word → List ℤ
  | .empty => []
  | .step d => [d]
  | .append left right => left.moves ++ right.moves

def Word.readMasks : Word → Mask → List Mask
  | .empty, _ => []
  | .step d, m => [⟨m.low && decide ((0 : ℤ) = min 0 d),
                     m.high && decide ((0 : ℤ) = max 0 d)⟩]
  | .append left right, m =>
    left.readMasks (leftMask left.extrema right.extrema m) ++
      right.readMasks (rightMask left.extrema right.extrema m)

def exactReads (lo hi : ℤ) : ℤ → List ℤ → List Mask
  | _, [] => []
  | start, d :: rest =>
    ⟨decide (start = lo), decide (start = hi)⟩ :: exactReads lo hi (start + d) rest

theorem exactReads_append (lo hi start : ℤ) (left right : List ℤ) :
    exactReads lo hi start (left ++ right) =
      exactReads lo hi start left ++ exactReads lo hi (start + left.sum) right := by
  induction left generalizing start with
  | nil => simp [exactReads]
  | cons d rest ih =>
    simp only [List.cons_append, exactReads, ih, List.sum_cons, add_assoc]

theorem Word.shift_extrema (word : Word) : word.extrema.shift = word.moves.sum := by
  induction word with
  | empty => rfl
  | step d => simp [Word.extrema, Word.moves]
  | append left right hl hr => simp [Word.extrema, Word.moves, Extrema.join, hl, hr]

def staysInside (lo hi : ℤ) : ℤ → List ℤ → Prop
  | start, [] => lo ≤ start ∧ start ≤ hi
  | start, d :: rest => (lo ≤ start ∧ start ≤ hi) ∧ staysInside lo hi (start + d) rest

theorem staysInside_append (lo hi start : ℤ) (left right : List ℤ) :
    staysInside lo hi start (left ++ right) ↔
      staysInside lo hi start left ∧ staysInside lo hi (start + left.sum) right := by
  induction left generalizing start with
  | nil =>
    change staysInside lo hi start right ↔ (lo ≤ start ∧ start ≤ hi) ∧
      staysInside lo hi (start + 0) right
    simp only [add_zero]
    cases right <;> simp only [staysInside] <;> tauto
  | cons d rest ih =>
    simp only [List.cons_append, staysInside, ih, List.sum_cons, ← add_assoc]
    tauto

theorem Word.contained_iff_inside (word : Word) (start lo hi : ℤ) :
    contained start lo hi word.extrema ↔ staysInside lo hi start word.moves := by
  induction word generalizing start with
  | empty => simp [contained, staysInside, Word.extrema, Word.moves]
  | step d =>
    simp only [contained, Word.extrema, Word.moves, staysInside, add_min, add_max,
      add_zero, le_min_iff, max_le_iff]
    tauto
  | append left right il ir =>
    simp only [Word.extrema, Word.moves, contained_join, staysInside_append, il,
      ir, Word.shift_extrema]

/-- A guarded expansion needs only the two endpoint bits at each
nonterminal. Its annotation gives the endpoint observations before each move. -/
theorem Word.readMasks_exact (word : Word) (start lo hi : ℤ)
    (guard : contained start lo hi word.extrema) :
    word.readMasks (attained start lo hi word.extrema) = exactReads lo hi start word.moves := by
  induction word generalizing start with
  | empty => rfl
  | step d =>
    have lowNonpos : min (0 : ℤ) d ≤ 0 := min_le_left _ _
    have highNonneg : 0 ≤ max (0 : ℤ) d := le_max_left _ _
    have lowBound : lo ≤ start + min 0 d := guard.1
    have highBound : start + max 0 d ≤ hi := guard.2
    have low : (start + min 0 d = lo ∧ (0 : ℤ) = min 0 d) ↔ start = lo := by omega
    have high : (start + max 0 d = hi ∧ (0 : ℤ) = max 0 d) ↔ start = hi := by omega
    change [Mask.mk (decide (start + min 0 d = lo) && decide ((0 : ℤ) = min 0 d))
      (decide (start + max 0 d = hi) && decide ((0 : ℤ) = max 0 d))] =
      [Mask.mk (decide (start = lo)) (decide (start = hi))]
    rw [(bool_and_decide _ _).trans (bool_decide_congr low),
      (bool_and_decide _ _).trans (bool_decide_congr high)]
  | append left right il ir =>
    obtain ⟨gl, gr⟩ := (contained_join start lo hi left.extrema right.extrema).mp guard
    obtain ⟨ml, mr⟩ := attained_children start lo hi left.extrema right.extrema guard
    simp only [Word.readMasks, Word.extrema, Word.moves]
    rw [← ml, ← mr, il start gl, ir (start + left.extrema.shift) gr, exactReads_append,
      Word.shift_extrema]


end PvsNP.ExtremalEndpointMasks

open PvsNP.ExtremalEndpointMasks

theorem solution (start lo hi shift leftLow leftHigh rightLow rightHigh : ℤ)
    (guard : lo ≤ start + min leftLow (shift + rightLow) ∧
      start + max leftHigh (shift + rightHigh) ≤ hi) :
    let mode := fun (base low high : ℤ) =>
      (decide (base + low = lo), decide (base + high = hi))
    let wholeLow := min leftLow (shift + rightLow)
    let wholeHigh := max leftHigh (shift + rightHigh)
    let whole := mode start wholeLow wholeHigh
    (mode start leftLow leftHigh =
      (whole.1 && decide (leftLow = wholeLow), whole.2 && decide (leftHigh = wholeHigh))) ∧
    (mode (start + shift) rightLow rightHigh =
      (whole.1 && decide (shift + rightLow = wholeLow),
       whole.2 && decide (shift + rightHigh = wholeHigh))) ∧
    (∀ (first second low high : ℤ) (offsets : List ℤ),
      (lo ≤ first + low ∧ first + high ≤ hi) →
      (lo ≤ second + low ∧ second + high ≤ hi) →
      mode first low high = mode second low high →
      (∀ x ∈ offsets, low ≤ x ∧ x ≤ high) →
      offsets.map (fun x => (decide (first + x = lo), decide (first + x = hi))) =
      offsets.map (fun x => (decide (second + x = lo), decide (second + x = hi)))) := by
  dsimp only
  let left : Extrema := ⟨shift, leftLow, leftHigh⟩
  let right : Extrema := ⟨0, rightLow, rightHigh⟩
  obtain ⟨firstMask, secondMask⟩ := attained_children start lo hi left right guard
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun m : Mask => (m.low, m.high)) firstMask
  · exact congrArg (fun m : Mask => (m.low, m.high)) secondMask
  · intro first second low high offsets guardFirst guardSecond same bounded
    let e : Extrema := ⟨0, low, high⟩
    have equal : attained first lo hi e = attained second lo hi e := by
      simp only [attained, Mask.mk.injEq]
      exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩
    exact read_offsets_eq lo hi first second e offsets guardFirst guardSecond equal bounded

#print axioms solution
