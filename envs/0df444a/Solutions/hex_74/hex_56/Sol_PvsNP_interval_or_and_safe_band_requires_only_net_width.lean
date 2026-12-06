-- Prove2me | solution 1 for PvsNP.interval_or_and_safe_band_requires_only_net_width
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:22:02.967476+00:00
-- url     : https://prove2.me/submissions/25ea6361-21ef-433f-b3b7-6d8ad4263f56

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.IntervalRecordMorphology

def dilation (row : Set ℤ) : Set ℤ := {x | x - 1 ∈ row ∨ x ∈ row ∨ x + 1 ∈ row}

def erosion (row : Set ℤ) : Set ℤ := {x | x - 1 ∈ row ∧ x ∈ row ∧ x + 1 ∈ row}

/-- Endpoints are stored once. The left endpoints of the one-runs move
in the opposite direction to the right endpoints. -/
def rowAt {m : ℕ} (left right : Fin m → ℤ) (level : ℤ) : Set ℤ :=
  {x | ∃ i, left i - level ≤ x ∧ x ≤ right i + level}

/-- At the low end every one-run is nonempty, and at the high end
consecutive one-runs still have at least one zero between them. -/
def SafeBand {m : ℕ} (left right : Fin m → ℤ) (low high : ℤ) : Prop :=
  (∀ i, left i - low ≤ right i + low) ∧
  (∀ i j, i < j → right i + high + 1 < left j - high)

theorem dilation_rowAt {m : ℕ} (left right : Fin m → ℤ) {level : ℤ}
    (nonempty : ∀ i, left i - level ≤ right i + level) :
    dilation (rowAt left right level) = rowAt left right (level + 1) := by
  ext x
  change ((∃ i, left i - level ≤ x-1 ∧ x-1 ≤ right i + level) ∨
    (∃ i, left i - level ≤ x ∧ x ≤ right i + level) ∨
    (∃ i, left i - level ≤ x+1 ∧ x+1 ≤ right i + level)) ↔
    ∃ i, left i - (level + 1) ≤ x ∧ x ≤ right i + (level + 1)
  constructor
  · rintro (⟨i, lo, hi⟩ | ⟨i, lo, hi⟩ | ⟨i, lo, hi⟩) <;> exact ⟨i, by omega, by omega⟩
  · rintro ⟨i, lo, hi⟩
    have h := nonempty i
    by_cases below : x < left i - level
    · exact Or.inr (Or.inr ⟨i, by omega, by omega⟩)
    by_cases above : right i + level < x
    · exact Or.inl ⟨i, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨i, by omega, by omega⟩)

private theorem neighbor_same_run {m : ℕ} (left right : Fin m → ℤ) {level x y : ℤ}
    (separate : ∀ i j, i < j → right i + level + 1 < left j - level)
    {i j : Fin m} (xi : left i - level ≤ x ∧ x ≤ right i + level)
    (yj : left j - level ≤ y ∧ y ≤ right j + level)
    (closeLeft : x ≤ y + 1) (closeRight : y ≤ x + 1) : i = j := by
  rcases lt_trichotomy i j with before | same | after
  · have gap := separate i j before
    omega
  · exact same
  · have gap := separate j i after
    omega

theorem erosion_rowAt {m : ℕ} (left right : Fin m → ℤ) {level : ℤ}
    (separate : ∀ i j, i < j → right i + level + 1 < left j - level) :
    erosion (rowAt left right level) = rowAt left right (level - 1) := by
  ext x
  change ((∃ i, left i - level ≤ x-1 ∧ x-1 ≤ right i + level) ∧
    (∃ i, left i - level ≤ x ∧ x ≤ right i + level) ∧
    (∃ i, left i - level ≤ x+1 ∧ x+1 ≤ right i + level)) ↔
    ∃ i, left i - (level - 1) ≤ x ∧ x ≤ right i + (level - 1)
  constructor
  · rintro ⟨⟨previous, previous_mem⟩, ⟨i, here⟩, ⟨next, next_mem⟩⟩
    have leftSame : previous = i :=
      neighbor_same_run left right separate previous_mem here (by omega) (by omega)
    have rightSame : next = i :=
      neighbor_same_run left right separate next_mem here (by omega) (by omega)
    subst previous
    subst next
    exact ⟨i, by omega, by omega⟩
  · rintro ⟨i, lo, hi⟩
    exact ⟨⟨i, by omega, by omega⟩, ⟨i, by omega, by omega⟩, ⟨i, by omega, by omega⟩⟩

def move (grow : Bool) (level : ℤ) : ℤ := if grow then level + 1 else level - 1

def applyStep (grow : Bool) (row : Set ℤ) : Set ℤ := if grow then dilation row else erosion row

/-- Execute a word of centered OR and AND updates in chronological order. -/
def execute (steps : List Bool) (row : Set ℤ) : Set ℤ := steps.foldl (fun x grow => applyStep grow x) row

/-- Replaying entries that stay within the safe band requires only the
last height. No interval or zero gap can disappear inside this band. -/
theorem replay_in_band {m : ℕ} (left right : Fin m → ℤ) {low high : ℤ}
    (safe : SafeBand left right low high) (steps : List Bool) (start : ℤ)
    (inside : ∀ p ∈ steps.scanl (fun level grow => move grow level) start, low ≤ p ∧ p ≤ high) :
    execute steps (rowAt left right start) =
      rowAt left right (steps.foldl (fun level grow => move grow level) start) := by
  induction steps generalizing start with
  | nil => rfl
  | cons grow rest ih =>
    have start_mem : start ∈ (grow :: rest).scanl (fun level grow => move grow level) start := by simp
    have start_safe := inside start start_mem
    have tail_safe : ∀ p ∈ rest.scanl (fun level grow => move grow level) (move grow start),
        low ≤ p ∧ p ≤ high := by
      intro p hp
      apply inside p
      simpa only [List.scanl_cons, List.mem_cons] using Or.inr hp
    have step_eq : applyStep grow (rowAt left right start) = rowAt left right (move grow start) := by
      cases grow
      · simp only [applyStep, move, Bool.false_eq_true, if_false]
        apply erosion_rowAt
        intro i j before
        have at_high := safe.2 i j before
        omega
      · simp only [applyStep, move, if_true]
        apply dilation_rowAt
        intro i
        have at_low := safe.1 i
        omega
    simp only [execute, List.foldl_cons, step_eq]
    exact ih _ tail_safe

/-- A translated copy of a fixed compressed word can extend both old
records only while the old span is strictly narrower than its own. Once
this span is already attained, no placement can extend both records. -/
theorem two_records_at_most_once (oldLow oldHigh relativeLow relativeHigh
    firstStart laterStart laterLow laterHigh : ℤ)
    (extendsLow : firstStart + relativeLow < oldLow)
    (extendsHigh : oldHigh < firstStart + relativeHigh)
    (retainsLow : laterLow ≤ firstStart + relativeLow)
    (retainsHigh : firstStart + relativeHigh ≤ laterHigh) :
    oldHigh - oldLow < relativeHigh - relativeLow ∧
    ¬ (laterStart + relativeLow < laterLow ∧ laterHigh < laterStart + relativeHigh) := by
  omega


/-- All visits whose expansion extends both earlier records have distinct
grammar labels, provided the later records include the earlier expansion. -/
theorem at_most_one_split_per_label {n g : ℕ} (label : Fin n → Fin g)
    (relativeLow relativeHigh : Fin g → ℤ) (start oldLow oldHigh : Fin n → ℤ)
    (growsBoth : ∀ i, start i + relativeLow (label i) < oldLow i ∧
      oldHigh i < start i + relativeHigh (label i))
    (retains : ∀ i j, i < j → oldLow j ≤ start i + relativeLow (label i) ∧
      start i + relativeHigh (label i) ≤ oldHigh j) :
    n ≤ g := by
  have distinct (i j : Fin n) (before : i < j) : label i ≠ label j := by
    intro same
    obtain ⟨low₁, high₁⟩ := growsBoth i
    obtain ⟨low₂, high₂⟩ := growsBoth j
    obtain ⟨keepLow, keepHigh⟩ := retains i j before
    rw [← same] at low₂ high₂
    exact (two_records_at_most_once _ _ _ _ _ _ _ _
      low₁ high₁ keepLow keepHigh).2 ⟨low₂, high₂⟩
  have injective : Function.Injective label := by
    intro i j same
    rcases lt_trichotomy i j with before | equal | after
    · exact (distinct i j before same).elim
    · exact equal
    · exact (distinct j i after same.symm).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective label injective


/-- Neighboring expanded ranges become one interval when they meet
or are adjacent on the integer tape. -/
theorem merge_touching (left₁ right₁ left₂ right₂ : ℤ)
    (left_order : left₁ ≤ left₂) (right_order : right₁ ≤ right₂)
    (touching : left₂ ≤ right₁ + 1) :
    Set.Icc left₁ right₁ ∪ Set.Icc left₂ right₂ = Set.Icc left₁ right₂ := by
  ext x
  change ((left₁ ≤ x ∧ x ≤ right₁) ∨ (left₂ ≤ x ∧ x ≤ right₂)) ↔
    left₁ ≤ x ∧ x ≤ right₂
  constructor
  · rintro (⟨lo, hi⟩ | ⟨lo, hi⟩) <;> exact ⟨by omega, by omega⟩
  · rintro ⟨lo, hi⟩
    by_cases within : x ≤ right₁
    · exact Or.inl ⟨lo, within⟩
    · exact Or.inr ⟨by omega, hi⟩

/-- Deleting runs and replacing consecutive groups of runs by their outer
endpoints keeps the old band safe. The new extremum is checked separately. -/
theorem ordered_groups_preserve_band {m n : ℕ} (left right : Fin m → ℤ)
    {low high : ℤ} (ordered : low ≤ high) (safe : SafeBand left right low high)
    (first last : Fin n → Fin m) (valid : ∀ i, first i ≤ last i)
    (separate : ∀ i j, i < j → last i < first j) :
    SafeBand (fun i => left (first i)) (fun i => right (last i)) low high := by
  constructor
  · intro i
    change left (first i) - low ≤ right (last i) + low
    rcases lt_or_eq_of_le (valid i) with earlier | same
    · have before := safe.1 (first i)
      have between := safe.2 (first i) (last i) earlier
      have after := safe.1 (last i)
      omega
    · rw [same]
      exact safe.1 (last i)
  · intro i j before
    exact safe.2 (last i) (first j) (separate i j before)


/-- Translation by the signed tape displacement. -/
def translate (drift : ℤ) (row : Set ℤ) : Set ℤ := {x | x - drift ∈ row}

def forwardOr (width : ℕ) (row : Set ℤ) : Set ℤ :=
  {x | ∃ y ∈ row, x ≤ y ∧ y ≤ x + width}

def backwardAnd (width : ℕ) (row : Set ℤ) : Set ℤ :=
  {x | ∀ y, x - width ≤ y → y ≤ x → y ∈ row}

theorem intervalOr_factors (base : ℤ) (width : ℕ) (row : Set ℤ) :
    {x : ℤ | ∃ y ∈ row, x + base ≤ y ∧ y ≤ x + base + width} =
      translate (-base) (forwardOr width row) := by
  ext x
  change (∃ y ∈ row, x + base ≤ y ∧ y ≤ x + base + width) ↔
    ∃ y ∈ row, x - (-base) ≤ y ∧ y ≤ x - (-base) + width
  rw [sub_neg_eq_add]

theorem intervalAnd_factors (base : ℤ) (width : ℕ) (row : Set ℤ) :
    {x : ℤ | ∀ y, x + base ≤ y → y ≤ x + base + width → y ∈ row} =
      translate (-(base + width)) (backwardAnd width row) := by
  ext x
  change (∀ y, x + base ≤ y → y ≤ x + base + width → y ∈ row) ↔
    ∀ y, x - (-(base + width)) - width ≤ y → y ≤ x - (-(base + width)) → y ∈ row
  rw [show x - (-(base + width)) - width = x+base by omega,
    show x - (-(base + width)) = x+base+width by omega]

/-- In coordinates without the running translation, only one endpoint
of each run needs to move when the accumulated width changes. -/
def leftRowAt {m : ℕ} (left right : Fin m → ℤ) (width : ℤ) : Set ℤ :=
  {x | ∃ i, left i - width ≤ x ∧ x ≤ right i}

theorem forwardOr_leftRowAt {m : ℕ} (left right : Fin m → ℤ) (step : ℕ) (width : ℤ)
    (nonempty : ∀ i, left i - width ≤ right i) :
    forwardOr step (leftRowAt left right width) = leftRowAt left right (width + step) := by
  ext x
  change (∃ y, (∃ i, left i - width ≤ y ∧ y ≤ right i) ∧ x ≤ y ∧ y ≤ x + step) ↔
    ∃ i, left i - (width + step) ≤ x ∧ x ≤ right i
  constructor
  · rintro ⟨y, ⟨i, lo, hi⟩, before, after⟩
    exact ⟨i, by omega, by omega⟩
  · rintro ⟨i, lo, hi⟩
    have h := nonempty i
    by_cases below : x < left i - width
    · exact ⟨left i - width, ⟨i, by omega, h⟩, by omega, by omega⟩
    · exact ⟨x, ⟨i, by omega, hi⟩, le_rfl, by omega⟩

theorem backwardAnd_leftRowAt {m : ℕ} (left right : Fin m → ℤ) (step : ℕ) (width : ℤ)
    (separate : ∀ i j, i < j → right i + 1 < left j - width) :
    backwardAnd step (leftRowAt left right width) = leftRowAt left right (width - step) := by
  ext x
  change (∀ y, x - step ≤ y → y ≤ x → ∃ i, left i - width ≤ y ∧ y ≤ right i) ↔
    ∃ i, left i - (width - step) ≤ x ∧ x ≤ right i
  constructor
  · intro h
    obtain ⟨i, atLeft, atRight⟩ := h x (by omega) le_rfl
    refine ⟨i, ?_, atRight⟩
    by_contra! notEnough
    let gap := left i - width - 1
    obtain ⟨j, gapLeft, gapRight⟩ := h gap (by dsimp [gap]; omega) (by dsimp [gap]; omega)
    dsimp [gap] at gapLeft gapRight
    rcases lt_trichotomy j i with before | same | after
    · have space := separate j i before
      omega
    · subst j
      omega
    · have space := separate i j after
      omega
  · rintro ⟨i, lo, hi⟩ y ylo yhi
    exact ⟨i, by omega, by omega⟩


def leftBandSafe {m : ℕ} (left right : Fin m → ℤ) (low high : ℤ) : Prop :=
  (∀ i, left i - low ≤ right i) ∧
  (∀ i j, i < j → right i + 1 < left j - high)

abbrev Window := Bool × ℕ

def windowHeight (level : ℤ) (window : Window) : ℤ :=
  if window.1 then level + window.2 else level - window.2

def windowStep (row : Set ℤ) (window : Window) : Set ℤ :=
  if window.1 then forwardOr window.2 row else backwardAnd window.2 row

/-- After factoring out translation, arbitrarily many interval updates
inside the record band have precisely the effect of their net width. -/
theorem replay_weighted_band {m : ℕ} (left right : Fin m → ℤ) {low high : ℤ}
    (safe : leftBandSafe left right low high) (steps : List Window) (start : ℤ)
    (inside : ∀ p ∈ steps.scanl windowHeight start, low ≤ p ∧ p ≤ high) :
    steps.foldl windowStep (leftRowAt left right start) =
      leftRowAt left right (steps.foldl windowHeight start) := by
  induction steps generalizing start with
  | nil => rfl
  | cons window rest ih =>
    have start_mem : start ∈ (window :: rest).scanl windowHeight start := by simp
    have start_safe := inside start start_mem
    have tail_safe : ∀ p ∈ rest.scanl windowHeight (windowHeight start window), low ≤ p ∧ p ≤ high := by
      intro p hp
      apply inside p
      simpa only [List.scanl_cons, List.mem_cons] using Or.inr hp
    have step_eq : windowStep (leftRowAt left right start) window =
        leftRowAt left right (windowHeight start window) := by
      by_cases grow : window.1 = true
      · simp only [windowStep, windowHeight, grow, if_true]
        apply forwardOr_leftRowAt
        intro i
        have at_low := safe.1 i
        omega
      · simp only [windowStep, windowHeight, grow]
        apply backwardAnd_leftRowAt
        intro i j before
        have at_high := safe.2 i j before
        omega
    simpa only [List.foldl_cons, step_eq] using ih _ tail_safe

end PvsNP.IntervalRecordMorphology

theorem solution {m : ℕ} (left right : Fin m → ℤ) (low high : ℤ)
    (nonempty : ∀ i, left i - low ≤ right i)
    (separated : ∀ i j, i < j → right i + 1 < left j - high)
    (steps : List (Bool × ℕ)) (start : ℤ) :
    let row := fun (level : ℤ) => ({x | ∃ i, left i - level ≤ x ∧ x ≤ right i} : Set ℤ)
    let levelStep := fun (level : ℤ) (step : Bool × ℕ) =>
      if step.1 then level + (step.2 : ℤ) else level - (step.2 : ℤ)
    let windowStep : Set ℤ → (Bool × ℕ) → Set ℤ := fun current step =>
      if step.1 then {x | ∃ y ∈ current, x ≤ y ∧ y ≤ x + step.2}
      else {x | ∀ y, x - step.2 ≤ y → y ≤ x → y ∈ current}
    (∀ level ∈ steps.scanl levelStep start, low ≤ level ∧ level ≤ high) →
      steps.foldl windowStep (row start) = row (steps.foldl levelStep start) := by
  dsimp only
  intro inside
  exact PvsNP.IntervalRecordMorphology.replay_weighted_band left right
    ⟨nonempty, separated⟩ steps start inside
